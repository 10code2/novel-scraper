#!/usr/bin/env python
# -*- coding: utf-8 -*-
"""通用小说抓取脚本（纯 requests，不依赖浏览器）

换站点只改 --url，不改代码。
================================================
自动完成：
  - 目录发现：当前页不是目录时，自动找「目录 / 章节列表」入口
  - 章节识别：按 URL 前缀分组 + 「第X章」标题占比打分，不依赖写死的 ID 规则
  - 目录翻页：自动跟进「下一页」，直到无新增章节
  - 正文提取：已知选择器优先，未命中则按「中文密度 - 链接密度」打分
  - 噪声清洗：去掉「如果出现文字缺失…」「上一章(←)」「下一章(→)」这类站点提示
  - 字体反混淆：自动解析 @font-face 的 base64 字体，还原私有区码位
  - 图片字还原：站点把敏感字做成 /asset/fonts/N.png 小图，用本机字体做像素比对认回来
  - 断点续传：已下载章节跳过；失败章节记入 failed.txt

安装依赖：
  python -m pip install requests beautifulsoup4 fonttools brotli pillow numpy
  （brotli 只在字体是 woff2、或服务器返回 br 压缩时需要）
  （pillow/numpy 只在还原图片字时需要，缺了会留 □）

用法示例（推荐：直接给书号）：
  python novel_scraper.py --id 11081                       # 下载编号 11081 的书
  python novel_scraper.py --id 11081 --list-only           # 只看目录
  python novel_scraper.py --id 11081 --limit 5             # 先试 5 章
  python novel_scraper.py --id 11081 --start 100 --end 200
  python novel_scraper.py --id 11081 --out "D:\小说\花都收美传"

输出方式：
  默认  → <输出目录>/<书名>.txt，整本一个文件
  --split → 每章一个 0001_xxx.txt，配 --merge 再额外合成一本

断点续传：
  整本模式把每章先存进 .chapters/ 缓存，最后按章号顺序拼成一个 txt；
  中断后重跑同一条命令，只补缺失的章节，顺序不会乱。
  已下完但想重新过滤噪声行：--reclean（不联网，直接改缓存再重拼）。

图片字字典：
  认出来的「文件名 -> 字」存在脚本同目录 font_img_map.json，整站共用。
  换书只补新增的编号，不用重认。想重认：删掉该 json 再跑。

站点规则（书号怎么变地址）：
  默认 https://www.xiyuexs.com/bookpage/{id}/
  换站点用 --base https://别的站 --path-template "/book/{id}/"
  规则太特殊时直接给 --url

其他：
  python novel_scraper.py --url https://xxx.com/book/12345/   # 直接给地址
  python novel_scraper.py --id 11081 --cookie "k=v" --proxy http://127.0.0.1:7890

关于本地环境被 TLS 重置（ConnectionResetError 10054）的站点：
  纯 requests 无法绕过 SNI 层阻断，这类站只能配代理（--proxy）或换网络环境。
"""

import argparse
import base64
import io
import json
import os
import random
import re
import sys
import time
from urllib.parse import urljoin, urlparse

import requests
from bs4 import BeautifulSoup
from requests.adapters import HTTPAdapter

try:
    from urllib3.util.retry import Retry
except ImportError:  # 极老版本 urllib3
    Retry = None

DEFAULT_UA = (
    "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 "
    "(KHTML, like Gecko) Chrome/131.0.0.0 Safari/537.36"
)

# 书号拼接规则：书号 11081 -> https://www.xiyuexs.com/bookpage/11081/
# 换站点改这两个默认值，或用 --base / --path-template 临时覆盖
DEFAULT_BASE = "https://www.xiyuexs.com"
DEFAULT_PATH = "/bookpage/{id}/"

# 常见正文容器，命中即用
CONTENT_SELECTORS = [
    "article", "div.article-content", "div.chapter-content", "div#chapter-content",
    "div.content", "div#content", "div.post-content", "div.entry-content",
    "div.read-content", "div#read-content", "div.book-content",
    "div.text", "div#text", "div.nr", "div#nr", "div.showtxt", "div#booktxt",
    "div.chapterContent", "div#chaptercontent", "div.reading-content",
]

# 这些词出现在 class/id 里，说明该容器不是正文
NAV_KEYWORDS = (
    "nav", "header", "footer", "side", "comment", "related", "menu",
    "breadcrumb", "toolbar", "top", "bottom", "advert", "ad-", "copyright",
)

# 正文里的整行噪声
JUNK_LINE_RE = re.compile(
    r"^\s*[(（]?\s*(继续阅读|上一章|下一章|返回目录|章节目录|加入书签|投推荐票|"
    r"章节报错|章节摘要|手机阅读|手机版阅读|最新网址|请收藏|本站|"
    r"本章未完|点击下一页|TOP|回到顶部|收起|展开)\s*[)）]?\s*$"
    r"|^\s*(www\.|https?://|m\.)",
    re.IGNORECASE,
)

CHAPTER_TEXT_RE = re.compile(r"^第?\s*[0-9零一二三四五六七八九十百千万两]+\s*[章节回卷话]")

NAV_TEXT = {
    "首页", "目录", "章节目录", "上一章", "下一章", "上页", "下页", "下一页",
    "尾页", "返回", "返回目录", "书架", "排行", "登录", "注册", "更多",
    "上一篇", "下一篇", "加入书签",
}
NEXT_TEXTS = {"下一页", "下页", "下一頁", "next", "›", ">", "»"}

# 翻页控件：无论指向哪里都不算章节
PAGER_RE = re.compile(
    r"^(上一页|下一页|上页|下页|上一頁|下一頁|首页|尾页|末页|第一页|最后一页|"
    r"第\s*\d+\s*页|\d{1,4}|next|prev|previous|first|last|«|»|‹|›)$", re.I)

# 这些不是书名
BAD_BOOK_NAMES = {"目录", "章节目录", "章节列表", "全部章节", "index", "首页", "章节"}


def is_nav(title):
    """判断链接文字是不是导航/翻页，而不是章节名。"""
    t = (title or "").strip()
    return t in NAV_TEXT or bool(PAGER_RE.match(t))


# 正文里的噪声行：句首关键词命中即整行丢弃
LINE_JUNK_PATTERNS = [
    JUNK_LINE_RE,
    re.compile(r"本章未完"),
    re.compile(r"^[(（]?\s*(请)?(点击|翻到|转到)下一页"),
    re.compile(r"^(最新|首发|本书|本站)(网址|域名)"),
    re.compile(r"^请?记住本书"),
    re.compile(r"^\s*(www\.|m\.|https?://)", re.I),
    # 「没有了」「上一章」「下一章」这类带箭头的翻页行，先按裸词匹配
    re.compile(r"^[(（\[【]?\s*(上一章|下一章|上一页|下一页|返回目录|目录|首页|尾页)\s*[)）\]】]?\s*$"),
]

# 站点提示语：文字缺失 / 取消转码 / 退出阅读模式 …（只在短行上判定，避免误伤正文）
MODE_NOTICE_RE = re.compile(
    r"(文字缺失|取消转码|退出阅读模式|阅读模式|开启转码|转码阅读|格式混乱|"
    r"字体显示|请刷新|重新加载)"
)
MODE_NOTICE_MAXLEN = 40

# 带箭头/括号装饰的导航行：「上一章(←)」「（→）下一章」「没有了(←)」
ARROW_RE = re.compile(r"[←→↑↓‹›«»<>]")
NAV_DECOR_RE = re.compile(r"[←→↑↓‹›«»<>()（）\[\]【】《》\s　]")
# 去掉装饰后落在这几个词上的，一定是导航
NAV_CORES = {
    "上一章", "下一章", "上一页", "下一页", "返回目录", "目录", "首页", "尾页",
    "本章完", "本章未完", "全文阅读", "加入书签", "投推荐票", "章节报错",
}
# 这几个词本身像正文，只有带箭头时才算导航
ARROW_ONLY_CORES = {"没有了", "上一章下一章", "下一章上一章", "上一章目录下一章"}

# 整行只由这些词拼成的，也是导航
NAV_TOKENS = NAV_TEXT | {
    "上一章", "下一章", "目录", "章节目录", "加入书签", "投推荐票",
    "返回目录", "章节报错", "手机阅读", "顶部", "首页", "上一页", "下一页",
}


def strip_inline_nav(line):
    """去掉粘在句尾的翻页导航，如「…站了起来。上一章锁情咒下一章(→)」。

    站点把翻页控件写进了正文最后一个 <p>，取整段文本时就会接到句子后面。
    只在「尾巴很短 + 含下一章/箭头 + 没有句末标点」时才切，避免误伤正文。
    """
    ln = line or ""
    cut = None
    for kw in ("上一章", "下一章", "返回目录", "加入书签", "本章未完"):
        i = ln.rfind(kw)
        if i > 0 and (cut is None or i < cut):
            cut = i
    if cut is None:
        return ln
    tail = ln[cut:]
    if len(tail) <= 30 and not re.search(r"[。！？…”』」]$", tail):
        if "下一章" in tail or "上一章" in tail or "→" in tail or "←" in tail:
            return ln[:cut].rstrip()
    return ln


def is_junk_line(line):
    ln = (line or "").strip()
    if not ln:
        return True
    if any(p.search(ln) for p in LINE_JUNK_PATTERNS):
        return True
    if len(ln) <= MODE_NOTICE_MAXLEN and MODE_NOTICE_RE.search(ln):
        return True
    core = NAV_DECOR_RE.sub("", ln)
    if core in NAV_CORES:
        return True
    if ARROW_RE.search(ln) and core in ARROW_ONLY_CORES:
        return True
    toks = [t for t in re.split(r"[\s\|/·•,，。:：、\-–—]+", ln) if t]
    return bool(toks) and len(toks) <= 6 and all(t in NAV_TOKENS for t in toks)


def clean_chapter_text(text):
    """把已落盘的章节文本重新过一遍噪声过滤，返回 head\\n\\nbody\\n\\n。"""
    keep = []
    for raw in text.splitlines():
        ln = strip_inline_nav(raw.strip()).strip()
        if ln and not is_junk_line(ln):
            keep.append(ln)
    if not keep:
        return text
    head, body = keep[0], keep[1:]
    return head + "\n\n" + "\n".join(body) + "\n\n"


# --------------------------------------------------------------------------- #
# 图片字还原：站点把部分汉字换成 <img src="/asset/fonts/N.png">，需要认回来
# --------------------------------------------------------------------------- #
FONT_IMG_SRC_RE = re.compile(r"/asset/fonts/(\d+)\.png", re.I)
FONT_IMG_MARK_RE = re.compile(r"\u27e6(\d+)\u27e7")
IMG_UNKNOWN = "□"
FONTMAP_PATH = os.path.join(
    os.path.dirname(os.path.abspath(__file__)), "font_img_map.json")


def load_fontmap():
    if not os.path.exists(FONTMAP_PATH):
        return {}
    try:
        with open(FONTMAP_PATH, "r", encoding="utf-8") as f:
            return {str(k): str(v) for k, v in json.load(f).items()}
    except Exception:
        return {}


def save_fontmap(mp):
    tmp = FONTMAP_PATH + ".part"
    with open(tmp, "w", encoding="utf-8") as f:
        json.dump(mp, f, ensure_ascii=False, indent=0, sort_keys=True)
    os.replace(tmp, FONTMAP_PATH)


def substitute_font_imgs(text, fmap, pending, keep_unknown=False):
    """把 ⟦N⟧ 标记换成真字。keep_unknown=True 时识不出的先保留标记。"""
    def rep(m):
        n = m.group(1)
        if n in fmap:
            return fmap[n]
        pending.add(n)
        return m.group(0) if keep_unknown else IMG_UNKNOWN
    return FONT_IMG_MARK_RE.sub(rep, text)


def bake_marks(path, fmap):
    """把已落盘文件里的 ⟦N⟧ 标记换成字（识不出的变 □），原地原子替换。"""
    with open(path, "r", encoding="utf-8") as f:
        old = f.read()
    if "\u27e6" not in old:
        return False
    new = substitute_font_imgs(old, fmap, set(), keep_unknown=False)
    with open(path + ".part", "w", encoding="utf-8") as f:
        f.write(new)
    os.replace(path + ".part", path)
    return new != old


# ---- 像素匹配 OCR：用本机中文字体渲染候选字，和 30×30 图片字比对 ---- #
OCR_SIZE = 32
OCR_FONTS = [
    (r"C:\Windows\Fonts\msyh.ttc", 0),
    (r"C:\Windows\Fonts\simhei.ttf", 0),
    (r"C:\Windows\Fonts\simsun.ttc", 0),
]
_TEMPLATES = None
_CAND_CHARS = None
_CAND_PENALTY = None
# 非 GB2312 字（生僻字、繁体）扣一点分：字形相近时优先简体常用字
RARE_PENALTY = 0.05


def _gb2312_set():
    s = set()
    for b1 in range(0xB0, 0xF8):
        for b2 in range(0xA1, 0xFF):
            try:
                s.add(bytes([b1, b2]).decode("gb2312"))
            except UnicodeDecodeError:
                pass
    return s


def _ocr_norm(arr, thresh=40):
    import numpy as np
    a = arr.astype(np.float32)
    a = a / max(float(a.max()), 1e-6) * 255.0
    m = a > thresh
    if not m.any():
        return np.zeros((OCR_SIZE, OCR_SIZE), np.float32)
    ys, xs = np.where(m)
    crop = a[ys.min():ys.max() + 1, xs.min():xs.max() + 1]
    from PIL import Image
    im = Image.fromarray(crop.astype(np.uint8)).resize(
        (OCR_SIZE, OCR_SIZE), Image.LANCZOS)
    return np.asarray(im, np.float32) / 255.0


def _ocr_render(ch, font_path, index, buf=None):
    import numpy as np
    from PIL import Image, ImageDraw, ImageFont
    font = buf.get("font") if buf is not None else None
    if font is None:
        font = ImageFont.truetype(font_path, 40, index=index)
        if buf is not None:
            buf["font"] = font
    im = Image.new("L", (64, 64), 0)
    ImageDraw.Draw(im).text((8, 6), ch, fill=255, font=font)
    return _ocr_norm(np.asarray(im))


def _ocr_candidates():
    # 全字库（CJK 基本区）而不是 GB2312：小说里的生僻字、脏字常在一二级字库之外，
    # 候选集小了就会退而求其次（「屄」被认成「仄」、「肏」被认成「龠」）
    return [chr(c) for c in range(0x4E00, 0x9FA6)]


def _build_templates():
    """每个字体一组单位向量模板矩阵，供批量比对。"""
    global _TEMPLATES, _CAND_CHARS, _CAND_PENALTY
    if _TEMPLATES is not None:
        return _TEMPLATES, _CAND_CHARS
    import numpy as np
    _CAND_CHARS = _ocr_candidates()
    common = _gb2312_set()
    _CAND_PENALTY = np.array(
        [0.0 if c in common else RARE_PENALTY for c in _CAND_CHARS], np.float32)
    mats = []
    for fp, idx in OCR_FONTS:
        if not os.path.exists(fp):
            continue
        m = np.zeros((len(_CAND_CHARS), OCR_SIZE * OCR_SIZE), np.float32)
        buf = {}
        for i, c in enumerate(_CAND_CHARS):
            m[i] = _ocr_render(c, fp, idx, buf=buf).ravel()
        m -= m.mean(axis=1, keepdims=True)
        norm = np.linalg.norm(m, axis=1, keepdims=True)
        norm[norm == 0] = 1.0
        mats.append(m / norm)
    _TEMPLATES = mats
    return _TEMPLATES, _CAND_CHARS


def ocr_font_image(png_bytes, templates=None, chars=None):
    """返回 (字, 置信度)。置信度是各字体余弦相似度之和的平均，0~1。"""
    import numpy as np
    from PIL import Image
    if templates is None:
        templates, chars = _build_templates()
    img = _ocr_norm(np.asarray(Image.open(io.BytesIO(png_bytes)).convert("L")))
    x = img.ravel()
    x = x - x.mean()
    nx = np.linalg.norm(x)
    if nx == 0:
        return "", 0.0
    x = x / nx
    total = np.zeros(len(chars), np.float32)
    for m in templates:
        total += m @ x
    total /= len(templates)
    if _CAND_PENALTY is not None:
        total -= _CAND_PENALTY
    best = int(np.argmax(total))
    return chars[best], float(total[best])


def resolve_font_images(fetcher, ids, base, fmap, min_score=0.55, verbose=True):
    """下载缺失的图片字并识别，返回 {id: 字}；低置信度的也写进去但会提示。"""
    if not ids:
        return {}
    try:
        import numpy as np  # noqa: F401
        from PIL import Image  # noqa: F401
    except ImportError:
        print("缺少 pillow / numpy，无法还原图片字："
              "pip install pillow numpy（或加 --no-img-ocr 跳过）")
        return {}
    templates, chars = _build_templates()
    got, low = {}, []
    for i, n in enumerate(sorted(ids, key=lambda v: int(v)), 1):
        url = urljoin(base.rstrip("/") + "/", f"asset/fonts/{n}.png")
        try:
            ch, sc = ocr_font_image(fetcher.get_bytes(url), templates, chars)
        except Exception as e:
            if verbose:
                print(f"  图片字 {n} 取回失败：{e}")
            continue
        if ch and sc >= min_score:
            got[n] = ch
            fmap[n] = ch
        elif ch:
            got[n] = ch
            fmap[n] = ch
            low.append((n, ch, round(sc, 2)))
    if verbose:
        print(f"图片字还原：{len(got)} 个，其中低置信度 {len(low)} 个"
              + (f"（{'、'.join(f'{n}:{c}({s})' for n, c, s in low[:10])}…）" if low else ""))
    return got

FONT_FACE_RE = re.compile(r"@font-face\s*\{([^}]*)\}", re.S)
FONT_B64_RE = re.compile(
    r"url\(\s*['\"]?data:[^,;]*[;,]base64,([A-Za-z0-9+/=\s]+?)['\"]?\s*\)", re.S
)
ZH_RE = re.compile(r"[\u4e00-\u9fff]")


def zh_count(text):
    return len(ZH_RE.findall(text or ""))


def visible_len(text):
    """可读字符数：中文 + 私有区码位（字体反爬时正文就是这些字）。"""
    if not text:
        return 0
    n = 0
    for ch in text:
        cp = ord(ch)
        if cp >= 0x4E00 or 0xE000 <= cp <= 0xF8FF:
            n += 1
    return n


# --------------------------------------------------------------------------- #
# 抓取层
# --------------------------------------------------------------------------- #
class Fetcher:
    def __init__(self, timeout=20, retries=3, ua=DEFAULT_UA,
                 cookie=None, proxy=None, encoding=None):
        self.timeout = timeout
        self.encoding = encoding
        self.session = requests.Session()
        self.session.headers.update({
            "User-Agent": ua,
            "Accept": "text/html,application/xhtml+xml,application/xml;q=0.9,*/*;q=0.8",
            "Accept-Language": "zh-CN,zh;q=0.9,en;q=0.6",
            "Connection": "keep-alive",
        })
        if cookie:
            self.session.headers["Cookie"] = cookie
        if proxy:
            self.session.proxies.update({"http": proxy, "https": proxy})
        if Retry is not None:
            policy = Retry(
                total=retries, connect=retries, read=retries,
                backoff_factor=1.0,
                status_forcelist=(429, 500, 502, 503, 504),
                allowed_methods=("GET", "HEAD"),
            )
            adapter = HTTPAdapter(max_retries=policy, pool_maxsize=8)
            self.session.mount("http://", adapter)
            self.session.mount("https://", adapter)

    def get(self, url):
        last = None
        for attempt in range(1, 4):
            try:
                r = self.session.get(url, timeout=self.timeout)
                r.raise_for_status()
                if self.encoding:
                    r.encoding = self.encoding
                elif not r.encoding or r.encoding.lower() in ("iso-8859-1", "ascii"):
                    r.encoding = r.apparent_encoding or "utf-8"
                return r.text
            except Exception as e:
                last = e
                if attempt < 3:
                    time.sleep(1.2 * attempt)
        raise RuntimeError(f"打开失败 {url}：{type(last).__name__}: {last}")

    def get_bytes(self, url):
        last = None
        for attempt in range(1, 4):
            try:
                r = self.session.get(url, timeout=self.timeout)
                r.raise_for_status()
                return r.content
            except Exception as e:
                last = e
                if attempt < 3:
                    time.sleep(1.0 * attempt)
        raise RuntimeError(f"下载失败 {url}：{type(last).__name__}: {last}")

    def close(self):
        try:
            self.session.close()
        except Exception:
            pass


# --------------------------------------------------------------------------- #
# 字体反混淆
# --------------------------------------------------------------------------- #
def build_font_map(html):
    """从 @font-face 的 base64 字体还原「私有区码位 → 真字」映射。"""
    try:
        from fontTools.ttLib import TTFont
    except ImportError:
        return {}

    mp = {}
    for block in FONT_FACE_RE.findall(html):
        m = FONT_B64_RE.search(block)
        if not m:
            continue
        try:
            raw = base64.b64decode(re.sub(r"\s+", "", m.group(1)))
            font = TTFont(io.BytesIO(raw))
        except Exception:
            continue
        try:
            for cp, gname in (font.getBestCmap() or {}).items():
                mm = re.match(r"uni([0-9A-Fa-f]{4,6})", gname or "")
                if mm:
                    mp[cp] = chr(int(mm.group(1), 16))
        finally:
            try:
                font.close()
            except Exception:
                pass
    return mp


def decode_text(text, mp):
    """按映射表替换字符，返回 (新文本, 未命中数)。"""
    if not mp or not text:
        return text, 0
    out, miss = [], 0
    for ch in text:
        cp = ord(ch)
        if cp in mp:
            out.append(mp[cp])
        else:
            if 0xE000 <= cp <= 0xF8FF or cp >= 0xF0000:
                miss += 1
            out.append(ch)
    return "".join(out), miss


# --------------------------------------------------------------------------- #
# 目录解析
# --------------------------------------------------------------------------- #
def _anchor_groups(soup, base_url):
    """按 URL 父路径给链接分组，保持文档顺序。"""
    groups = {}
    for a in soup.find_all("a", href=True):
        href = a["href"].strip()
        if not href or href.startswith(("javascript:", "#", "mailto:")):
            continue
        url = urljoin(base_url, href)
        path = urlparse(url).path
        if not path or path.endswith("/"):
            continue
        title = (a.get("title") or a.get_text(" ", strip=True) or "").strip()
        if not title or len(title) > 60:
            continue
        groups.setdefault(path.rsplit("/", 1)[0], []).append((title, url))
    return groups


def parse_catalog(html, base_url):
    """从目录页提取 [(标题, 链接)]，自动挑主分组。"""
    soup = BeautifulSoup(html, "html.parser")
    groups = _anchor_groups(soup, base_url)

    best, best_score = None, 0
    for prefix, items in groups.items():
        real = [it for it in items if not is_nav(it[0])]
        if len(real) < 3:
            continue
        ratio = sum(bool(CHAPTER_TEXT_RE.match(t)) for t, _ in real) / len(real)
        score = len(real) * (1 + ratio)
        if score > best_score:
            best, best_score = prefix, score

    if best:
        items = [it for it in groups[best] if not is_nav(it[0])]
    else:
        items = [(a.get_text(" ", strip=True), urljoin(base_url, a["href"]))
                 for a in soup.find_all("a", href=True)
                 if CHAPTER_TEXT_RE.match(a.get_text(" ", strip=True))]

    seen, chapters = set(), []
    for title, url in items:
        key = url.split("?")[0]
        if key in seen:
            continue
        seen.add(key)
        chapters.append((title, url))
    return chapters


def find_next_page(html, base_url):
    soup = BeautifulSoup(html, "html.parser")
    for a in soup.find_all("a", href=True):
        text = a.get_text(" ", strip=True).lower()
        if text in NEXT_TEXTS or a.get("rel") == ["next"]:
            url = urljoin(base_url, a["href"])
            if url.split("#")[0] != base_url.split("#")[0]:
                return url
    return None


def find_catalog_link(html, base_url):
    soup = BeautifulSoup(html, "html.parser")
    for a in soup.find_all("a", href=True):
        if a.get_text(" ", strip=True) in {
            "目录", "章节目录", "章节列表", "查看目录", "全部章节", "全部章节列表"
        }:
            return urljoin(base_url, a["href"])
    return None


def collect_catalog(fetcher, url, max_pages=50):
    """抓目录并自动翻页，返回 (章节列表, 入口页 HTML, 目录页 HTML)。"""
    entry_html = fetcher.get(url)
    html = entry_html
    chapters = parse_catalog(html, url)

    if len(chapters) < 3:
        cat_url = find_catalog_link(html, url)
        if cat_url:
            print(f"当前页不像目录，改抓：{cat_url}")
            html = fetcher.get(cat_url)
            chapters = parse_catalog(html, cat_url)
            if len(chapters) >= 3:
                url = cat_url
    catalog_html = html

    page_url, pages = url, 1
    visited = {page_url}
    while pages < max_pages:
        nxt = find_next_page(html, page_url)
        if not nxt or nxt in visited:
            break
        visited.add(nxt)
        print(f"  目录翻页 {pages + 1}: {nxt}")
        html = fetcher.get(nxt)
        page_url = nxt
        pages += 1
        known = {u.split("?")[0] for _, u in chapters}
        added = [c for c in parse_catalog(html, nxt) if c[1].split("?")[0] not in known]
        if not added:
            break
        chapters.extend(added)
        time.sleep(0.3)

    return chapters, entry_html, catalog_html


# --------------------------------------------------------------------------- #
# 书名 / 作者 / 正文
# --------------------------------------------------------------------------- #
def _meta(soup, *names):
    for n in names:
        tag = soup.find("meta", attrs={"property": n}) or soup.find("meta", attrs={"name": n})
        if tag and tag.get("content"):
            return tag["content"].strip()
    return ""


def detect_book_info(html):
    soup = BeautifulSoup(html, "html.parser")
    name = _meta(soup, "og:novel:book_name", "og:title", "book_name")
    author = _meta(soup, "og:novel:author", "author")
    if not name:
        h1 = soup.find("h1")
        if h1:
            name = h1.get_text(" ", strip=True)
    if not name:
        t = soup.find("title")
        if t:
            name = re.split(r"[_|\-–—:：]", t.get_text(strip=True))[0]
    if not author:
        m = re.search(r"作\s*者[：:]\s*([^\s<|，,]{1,20})", soup.get_text(" ", strip=True))
        if m:
            author = m.group(1)
    return (name or "").strip(), (author or "").strip()


def _density_node(soup):
    """没命中已知选择器时，按「中文多、链接少」挑正文容器。"""
    best, best_score = None, 0
    for el in soup.find_all(["div", "article", "section", "td"]):
        cls = " ".join(el.get("class") or []).lower()
        eid = (el.get("id") or "").lower()
        if any(k in cls + " " + eid for k in NAV_KEYWORDS):
            continue
        text = el.get_text("\n", strip=True)
        zh = visible_len(text)
        if zh < 100:
            continue
        link_zh = sum(visible_len(a.get_text(" ", strip=True)) for a in el.find_all("a"))
        score = zh - 3 * link_zh
        if score > best_score:
            best, best_score = el, score
    return best


def extract_content(html):
    """返回 (章节标题, 正文)。"""
    soup = BeautifulSoup(html, "html.parser")
    for tag in soup(["script", "style", "noscript", "iframe", "ins", "svg", "form"]):
        tag.decompose()

    title = ""
    h1 = soup.find("h1")
    if h1:
        title = h1.get_text(" ", strip=True)
    if not title:
        t = soup.find("title")
        if t:
            title = re.split(r"[_|\-–—:：]", t.get_text(strip=True))[0].strip()

    node = None
    for sel in CONTENT_SELECTORS:
        c = soup.select_one(sel)
        if c and visible_len(c.get_text(" ")) >= 100:
            node = c
            break
    if node is None:
        node = _density_node(soup)

    if node is None:
        text = "\n".join(p.get_text("", strip=True) for p in soup.find_all("p"))
    else:
        # 图片字（站点防抓取把汉字换成小图）先落成 ⟦N⟧ 标记，事后再认字
        for img in node.find_all("img"):
            m = FONT_IMG_SRC_RE.search(img.get("src", ""))
            if m:
                img.replace_with("\u27e6" + m.group(1) + "\u27e7")
            else:
                img.decompose()
        for br in node.find_all("br"):
            br.replace_with("\n")
        # 按 <p> 取文本：图片字是行内的，用分隔符取会把句子切成碎片
        paras = node.find_all("p")
        if paras:
            text = "\n".join(p.get_text("") for p in paras)
        else:
            text = node.get_text("\n")

    lines, prev = [], None
    for raw in text.splitlines():
        ln = strip_inline_nav(raw.strip()).strip()
        if is_junk_line(ln):
            continue
        if ln == prev:
            continue
        lines.append(ln)
        prev = ln
    return title.strip(), "\n".join(lines)


# --------------------------------------------------------------------------- #
# 落盘
# --------------------------------------------------------------------------- #
def safe_filename(name, idx, maxlen=60):
    name = re.sub(r'[\\/:*?"<>|\r\n\t]', "_", name or "untitled").strip()
    name = re.sub(r"\s+", " ", name)
    return f"{idx:04d}_{name[:maxlen]}.txt"


def fetch_chapter(fetcher, url, decode_on, fallback_title="",
                  fmap=None, pending=None):
    """抓一章并还原内容，返回 (标题, 正文, 未映射字数)。"""
    html = fetcher.get(url)
    title, body = extract_content(html)
    miss = 0
    if decode_on:
        mp = build_font_map(html)
        if mp:
            title, _ = decode_text(title, mp)
            body, miss = decode_text(body, mp)
    if fmap is not None:
        pending = pending if pending is not None else set()
        body = substitute_font_imgs(body, fmap, pending, keep_unknown=True)
        title = substitute_font_imgs(title, fmap, pending, keep_unknown=True)
    if visible_len(body) < 100:
        raise RuntimeError("正文过短，可能提取失败")
    return (title or fallback_title), body, miss


def finalize_font_imgs(fetcher, base, fmap, pending, files, no_img_ocr=False):
    """识别还没收录的图片字并落字典，然后把文件的 ⟦N⟧ 标记烤成真字。"""
    if pending and not no_img_ocr:
        print(f"发现 {len(pending)} 个未收录的图片字，开始识别 ...")
        resolve_font_images(fetcher, pending, base, fmap)
        if fmap:
            save_fontmap(fmap)
        left = {n for n in pending if n not in fmap}
        if left:
            print(f"仍有 {len(left)} 个图片字没认出来，显示为 □。")
    if not fmap:
        return
    baked = 0
    for p in files:
        if os.path.exists(p) and bake_marks(p, fmap):
            baked += 1
    if baked:
        print(f"已把图片字还原进 {baked} 个章节文件。")


def main():
    ap = argparse.ArgumentParser(description="通用小说抓取脚本（纯 requests）")
    src = ap.add_mutually_exclusive_group(required=True)
    src.add_argument("--id", help="书号，如 11081")
    src.add_argument("--url", help="书页或目录页地址（站点特殊时用）")
    ap.add_argument("--base", default=DEFAULT_BASE,
                    help=f"站点根地址，默认 {DEFAULT_BASE}")
    ap.add_argument("--path-template", default=DEFAULT_PATH,
                    help=f"书号拼路径的模板，默认 {DEFAULT_PATH}")
    ap.add_argument("--out", default=None, help="输出目录（默认用书名）")
    ap.add_argument("--book-name", default=None, help="手动指定书名")
    ap.add_argument("--start", type=int, default=1)
    ap.add_argument("--end", type=int, default=0, help="0=到最后")
    ap.add_argument("--limit", type=int, default=0)
    ap.add_argument("--delay", type=float, default=0.5, help="每章间隔秒数")
    ap.add_argument("--overwrite", action="store_true")
    ap.add_argument("--split", action="store_true",
                    help="每章一个 txt（默认整本只输出一个文件）")
    ap.add_argument("--merge", action="store_true",
                    help="仅 --split 模式下有效：把单章再合成一本")
    ap.add_argument("--reclean", action="store_true",
                    help="不重新下载，只对已有 .chapters 缓存重新过滤噪声行并重拼整本")
    ap.add_argument("--no-img-ocr", action="store_true",
                    help="不识别站点图片字（会留 □），默认会自动识别并缓存字典")
    ap.add_argument("--max-pages", type=int, default=50, help="目录最多翻多少页")
    ap.add_argument("--timeout", type=int, default=20)
    ap.add_argument("--retries", type=int, default=3)
    ap.add_argument("--ua", default=DEFAULT_UA)
    ap.add_argument("--cookie", default=None, help="需要登录时传 Cookie 串")
    ap.add_argument("--proxy", default=None, help="代理，如 http://127.0.0.1:7890")
    ap.add_argument("--encoding", default=None, help="强制页面编码，如 gbk")
    ap.add_argument("--list-only", action="store_true", help="只列目录，不下载")
    ap.add_argument("--no-decode-font", action="store_true", help="关闭 webfont 还原")
    args = ap.parse_args()

    # 书号 -> 书页地址
    if not args.url:
        path = args.path_template.format(id=args.id).lstrip("/")
        args.url = urljoin(args.base.rstrip("/") + "/", path)
        print(f"书号 {args.id} -> {args.url}")

    fetcher = Fetcher(timeout=args.timeout, retries=args.retries, ua=args.ua,
                      cookie=args.cookie, proxy=args.proxy, encoding=args.encoding)
    try:
        print("正在读取目录页 ...")
        chapters, entry_html, catalog_html = collect_catalog(
            fetcher, args.url, args.max_pages)
        if not chapters:
            print("目录解析失败：没找到章节链接。可先加 --list-only 看页面结构。")
            sys.exit(1)
        print(f"目录共解析到 {len(chapters)} 章。")

        if args.list_only:
            for i, (title, url) in enumerate(chapters, 1):
                print(f"{i:04d}  {title}  {url}")
            return

        # 书名优先取入口页，入口页是目录页时再退回目录页
        book, author = detect_book_info(entry_html)
        if not book or book in BAD_BOOK_NAMES:
            b2, a2 = detect_book_info(catalog_html)
            book = book if book and book not in BAD_BOOK_NAMES else b2
            author = author or a2
        book = args.book_name or (book if book not in BAD_BOOK_NAMES else "") or "小说"
        out_dir = args.out or book
        os.makedirs(out_dir, exist_ok=True)
        print(f"书名：{book}" + (f"　作者：{author}" if author else ""))

        end = args.end if args.end > 0 else len(chapters)
        selected = [(i, t, u) for i, (t, u) in enumerate(chapters, 1)
                    if args.start <= i <= end]
        if args.limit > 0:
            selected = selected[:args.limit]
        if not selected:
            print("所选范围内没有章节。")
            sys.exit(1)
        print(f"本次下载 {len(selected)} 章（第 {selected[0][0]} ~ {selected[-1][0]} 章）。")

        decode_on = not args.no_decode_font
        total = len(chapters)
        failed = []
        # 图片字字典：全站共用，存在脚本同目录的 font_img_map.json
        fmap = load_fontmap()
        pending = set()

        if args.split:
            # 每章一个 txt（老行为，配合 --merge 可再合成一本）
            for idx, title, url in selected:
                path = os.path.join(out_dir, safe_filename(title, idx))
                if (os.path.exists(path) and os.path.getsize(path) > 50
                        and not args.overwrite):
                    print(f"[{idx}/{total}] 跳过（已存在） {title}")
                    continue
                try:
                    head, body, miss = fetch_chapter(
                        fetcher, url, decode_on, title, fmap, pending)
                    with open(path, "w", encoding="utf-8") as f:
                        f.write(head + "\n\n" + body + "\n")
                    flag = f"，{miss} 字未映射" if miss else ""
                    print(f"[{idx}/{total}] 完成 {head}（{len(body)} 字{flag}）")
                except Exception as e:
                    failed.append((idx, url))
                    print(f"[{idx}/{total}] 失败 {title}：{e}")
                time.sleep(args.delay + random.uniform(0, 0.3))

            # 图片字还原（split 模式就地改文件）
            finalize_font_imgs(
                fetcher, args.base, fmap, pending,
                [os.path.join(out_dir, safe_filename(t, i))
                 for i, (t, _u) in enumerate(chapters, 1)
                 if os.path.exists(os.path.join(out_dir, safe_filename(t, i)))],
                no_img_ocr=args.no_img_ocr)

            if args.merge:
                merged = os.path.join(out_dir, f"{book}_全集.txt")
                count = 0
                with open(merged, "w", encoding="utf-8") as out:
                    out.write(book + "\n" + (f"作者：{author}\n" if author else "") + "\n")
                    for idx, (title, _url) in enumerate(chapters, 1):
                        p = os.path.join(out_dir, safe_filename(title, idx))
                        if os.path.exists(p):
                            with open(p, "r", encoding="utf-8") as f:
                                out.write(f.read().strip() + "\n\n")
                            count += 1
                print(f"已合并 {count} 章到 {merged}")
        else:
            # 整本一个文件：每章先落隐藏缓存，最后按章号顺序拼装
            # （不能边下边追加，否则断点补下的章节会跑到书尾）
            spool = os.path.join(out_dir, ".chapters")
            os.makedirs(spool, exist_ok=True)
            if args.reclean:
                changed = 0
                for name in sorted(os.listdir(spool)):
                    if not name.endswith(".txt"):
                        continue
                    p = os.path.join(spool, name)
                    with open(p, "r", encoding="utf-8") as f:
                        old = f.read()
                    new = clean_chapter_text(old)
                    if new != old:
                        with open(p + ".part", "w", encoding="utf-8") as f:
                            f.write(new)
                        os.replace(p + ".part", p)
                        changed += 1
                print(f"已重过滤 {changed} 个章节缓存（未重新下载）。")
                selected = []
            print(f"待处理 {len(selected)} 章。")
            for idx, title, url in selected:
                cache = os.path.join(spool, f"{idx:04d}.txt")
                if (os.path.exists(cache) and os.path.getsize(cache) > 50
                        and not args.overwrite):
                    continue
                try:
                    head, body, miss = fetch_chapter(
                        fetcher, url, decode_on, title, fmap, pending)
                    tmp = cache + ".part"
                    with open(tmp, "w", encoding="utf-8") as f:
                        f.write(head + "\n\n" + body + "\n\n")
                    os.replace(tmp, cache)
                    flag = f"，{miss} 字未映射" if miss else ""
                    print(f"[{idx}/{total}] 完成 {head}（{len(body)} 字{flag}）")
                except Exception as e:
                    failed.append((idx, url))
                    print(f"[{idx}/{total}] 失败 {title}：{e}")
                time.sleep(args.delay + random.uniform(0, 0.3))

            # 图片字：先认没收录的，再把缓存里的 ⟦N⟧ 标记烤成真字
            finalize_font_imgs(
                fetcher, args.base, fmap, pending,
                [os.path.join(spool, n) for n in sorted(os.listdir(spool))
                 if n.endswith(".txt")],
                no_img_ocr=args.no_img_ocr)

            target = os.path.join(out_dir, f"{book}.txt")
            tmp_target = target + ".part"
            written = 0
            with open(tmp_target, "w", encoding="utf-8") as out:
                out.write(book + "\n" + (f"作者：{author}\n" if author else "") + "\n")
                for idx, (title, _url) in enumerate(chapters, 1):
                    cache = os.path.join(spool, f"{idx:04d}.txt")
                    if not os.path.exists(cache):
                        continue
                    with open(cache, "r", encoding="utf-8") as f:
                        out.write(f.read())
                    written += 1
            os.replace(tmp_target, target)
            size = os.path.getsize(target)
            print(f"已输出 {target}（{written}/{len(chapters)} 章，"
                  f"{size / 1024 / 1024:.2f} MB）")

        if failed:
            with open(os.path.join(out_dir, "failed.txt"), "w", encoding="utf-8") as f:
                for idx, url in failed:
                    f.write(f"{idx}\t{url}\n")
            print(f"有 {len(failed)} 章失败，已记录到 failed.txt，重跑会自动补。")
        print("全部完成。")
    finally:
        fetcher.close()


if __name__ == "__main__":
    main()