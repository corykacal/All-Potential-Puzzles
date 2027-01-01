"""Make the parts of the website's desktop that need no 3D: wallpaper, cube icon and pixel fonts.

    pip install numpy fonttools brotli
    python art/make_desktop.py

One letter pixel is a sixteenth of the font size, so 16px and 32px text is sharp.
"""
import sys
from pathlib import Path

import numpy as np
from fontTools.fontBuilder import FontBuilder
from fontTools.pens.ttGlyphPen import TTGlyphPen

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT/"art"))
from style import CUBE, CUBE_COLORS, GLYPHS, dither, glyph, grow, save_png, scene, stamp  # noqa: E402

PIXEL, NAME = 64, "Workshop Pixel"
ALIKE = {"\u2018": "'", "\u201c": '"', "\u201d": '"', "\u2014": "\u2013"}


def outline(mask):
    """Closed loops around the filled pixels, with the ink on the right."""
    pad = np.pad(mask, 1)
    after = {}
    for r, c in zip(*np.nonzero(mask)):
        x, y = int(c), 8 - int(r)
        for empty, start, end in ((pad[r, c+1], (x, y+1), (x+1, y+1)), (pad[r+1, c+2], (x+1, y+1), (x+1, y)),
                                  (pad[r+2, c+1], (x+1, y), (x, y)), (pad[r+1, c], (x, y), (x, y+1))):
            if not empty:
                after.setdefault(start, []).append(end)
    loops = []
    while after:
        start = at = next(iter(after))
        loop, way = [], None
        while True:
            # Where two pixels meet at a corner only, turn right and stay on the same one.
            ends = after[at]
            best = ends[0] if way is None or len(ends) == 1 else min(
                ends, key=lambda p: way[0]*(p[1]-at[1]) - way[1]*(p[0]-at[0]))
            ends.remove(best)
            if not ends:
                del after[at]
            step = (best[0]-at[0], best[1]-at[1])
            if step != way:
                loop.append(at)
            at, way = best, step
            if at == start:
                break
        first = (loop[1][0]-loop[0][0], loop[1][1]-loop[0][1])
        if first[0]*way[1] == first[1]*way[0]:
            loop.pop(0)
        loops.append(loop)
    return loops


def make(bold):
    chars = [*GLYPHS, *ALIKE]
    names = {c: f"uni{ord(c):04X}" for c in chars}
    shapes, widths = {".notdef": TTGlyphPen(None).glyph(), "space": TTGlyphPen(None).glyph()}, {".notdef": 6, "space": 4}
    for c in chars:
        mask = glyph(ALIKE.get(c, c))
        if bold:
            mask = np.pad(mask, ((0, 0), (0, 1))) | np.pad(mask, ((0, 0), (1, 0)))
        pen = TTGlyphPen(None)
        for loop in outline(mask):
            pen.moveTo(tuple(PIXEL*v for v in loop[0]))
            for point in loop[1:]:
                pen.lineTo(tuple(PIXEL*v for v in point))
            pen.closePath()
        shapes[names[c]], widths[names[c]] = pen.glyph(), mask.shape[1] + 1
    style = "Bold" if bold else "Regular"
    font = FontBuilder(16*PIXEL, isTTF=True)
    font.setupGlyphOrder(list(shapes))
    font.setupCharacterMap({32: "space", 160: "space", **{ord(c): n for c, n in names.items()}})
    font.setupGlyf(shapes)
    font.setupHorizontalMetrics({n: (w*PIXEL, getattr(shapes[n], "xMin", 0) or 0) for n, w in widths.items()})
    font.setupHorizontalHeader(ascent=12*PIXEL, descent=-4*PIXEL)
    font.setupNameTable({"familyName": NAME, "styleName": style, "fullName": f"{NAME} {style}",
                         "psName": f"WorkshopPixel-{style}", "version": "Version 1.0",
                         "copyright": "All Potential Puzzles. MIT License."})
    font.setupOS2(version=4, sTypoAscender=12*PIXEL, sTypoDescender=-4*PIXEL, sTypoLineGap=0, usWinAscent=12*PIXEL,
                  usWinDescent=4*PIXEL, sxHeight=7*PIXEL, sCapHeight=9*PIXEL, usWeightClass=700 if bold else 400,
                  fsSelection=0xA0 if bold else 0xC0)
    font.setupPost()
    font.font["head"].macStyle = int(bold)
    font.font["head"].created = font.font["head"].modified = 3881433600     # the same file on every run
    font.font.recalcTimestamp = False
    font.font.flavor = "woff2"
    path = ROOT/f"docs/pixel{'-bold' if bold else ''}.woff2"
    font.save(path)
    print("Wrote", path.relative_to(ROOT), path.stat().st_size, "bytes")


def backdrop():
    """Sky and floor for the page and the 3D view. Its horizon stays at 62.4% of any box."""
    save_png(ROOT/"docs/wallpaper.png", dither(scene(1280, 540, tile=.68)))


def cube():
    """The masthead's window icon, small for title bars and large for the browser tab."""
    art = np.zeros((16, 16, 3), np.uint8)
    stamp(art, [row[1:17] for row in CUBE.split()], 0, 0, CUBE_COLORS)
    inked = np.array([[c != "." for c in row[1:17].ljust(16, ".")] for row in CUBE.split()] + [[False]*16])
    save_png(ROOT/"docs/cube.png", art, inked)
    save_png(ROOT/"docs/favicon.png", grow(art, 9), grow(inked, 9))


if __name__ == "__main__":
    backdrop()
    cube()
    make(False)
    make(True)
