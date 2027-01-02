"""The house look in pixels. Sky, floor, window frame, lettering and one palette.

Everything is drawn at one art pixel, dithered to the colours of
all-potential-puzzles.png, then doubled. numpy only, so that the same file
runs inside Blender.
"""
import struct
import zlib
from pathlib import Path

import numpy as np

HERE = Path(__file__).resolve().parent
MASTHEAD = HERE / "all-potential-puzzles.png"
FACE, LIGHT, SHADE, DARK, BAR = (192,)*3, (255,)*3, (128,)*3, (0,)*3, (0, 0, 128)


# Files -----------------------------------------------------------------------
def read_png(path):
    """Any PNG without interlacing, as height × width × channels."""
    data = Path(path).read_bytes()
    at, packed, colors, clear = 8, b"", None, None
    while at < len(data):
        size, kind = struct.unpack(">I4s", data[at:at+8])
        body = data[at+8:at+8+size]
        at += 12 + size
        if kind == b"IHDR":
            w, h, bits, mode, _, _, interlace = struct.unpack(">IIBBBBB", body)
            if interlace:
                raise ValueError("Save the PNG without interlacing")
        elif kind == b"PLTE":
            colors = np.frombuffer(body, np.uint8).reshape(-1, 3)
        elif kind == b"tRNS":
            clear = np.frombuffer(body, np.uint8)
        elif kind == b"IDAT":
            packed += body
    channels = {0: 1, 2: 3, 3: 1, 4: 2, 6: 4}[mode]
    step, row = max(1, channels*bits//8), (w*channels*bits + 7)//8
    raw = np.frombuffer(zlib.decompress(packed), np.uint8).reshape(h, row + 1)
    out, above = np.zeros((h, row), np.uint8), np.zeros(row, np.int32)
    for y in range(h):
        rule, line = raw[y, 0], raw[y, 1:].astype(np.int32)
        if rule == 2:
            line = (line + above) & 255
        elif rule:
            # Each byte depends on its left neighbour. Walk one channel at a time.
            line, up = line.tolist(), above.tolist()
            for x in range(row):
                left = line[x-step] if x >= step else 0
                if rule == 1:
                    guess = left
                elif rule == 3:
                    guess = (left + up[x])//2
                else:
                    corner = up[x-step] if x >= step else 0
                    p = left + up[x] - corner
                    a, b, c = abs(p-left), abs(p-up[x]), abs(p-corner)
                    guess = left if a <= b and a <= c else up[x] if b <= c else corner
                line[x] = (line[x] + guess) & 255
            line = np.array(line, np.int32)
        above = out[y] = line
        above = above.astype(np.int32)
    if bits == 8:
        pixels = out.reshape(h, w, channels)
    elif bits == 16:
        pixels = out.reshape(h, w, channels, 2)[..., 0]
    else:
        pixels = np.unpackbits(out, axis=1).reshape(h, -1, bits)
        pixels = (pixels*(1 << np.arange(bits)[::-1])).sum(-1)[:, :w, None].astype(np.uint8)
    if mode != 3:
        return pixels
    pixels = pixels[..., 0]
    if clear is None:
        return colors[pixels]
    alpha = np.full(256, 255, np.uint8)
    alpha[:len(clear)] = clear
    return np.dstack([colors[pixels], alpha[pixels]])


def indexed(rgb, alpha=None):
    """Palette and index per pixel. With alpha, entry 0 is transparent."""
    key = (rgb.astype(np.uint32)*(1 << 16, 1 << 8, 1)).sum(-1)
    if alpha is not None:
        key = np.where(alpha > 0, key + 1, 0)
    colors, index = np.unique(key, return_inverse=True)
    if alpha is not None:
        if colors[0]:
            colors, index = np.r_[0, colors], index + 1
        colors = np.r_[0, colors[1:] - 1]
    if len(colors) > 256:
        raise ValueError(f"{len(colors)} colours. Dither before saving")
    table = np.stack([colors >> 16, colors >> 8 & 255, colors & 255], 1).astype(np.uint8)
    return table, index.reshape(rgb.shape[:2]).astype(np.uint8)


def save_png(path, rgb, alpha=None):
    """Indexed PNG at the smallest depth that holds the colours."""
    def chunk(kind, body):
        return struct.pack(">I", len(body)) + kind + body + struct.pack(">I", zlib.crc32(kind + body))
    table, index = indexed(rgb, alpha)
    h, w = index.shape
    bits = next(b for b in (1, 2, 4, 8) if len(table) <= 1 << b)
    if bits < 8:
        each = 8//bits
        index = np.pad(index, ((0, 0), (0, -w % each))).reshape(h, -1, each)
        index = (index*(1 << bits*np.arange(each)[::-1])).sum(-1).astype(np.uint8)
    lines = np.hstack([np.zeros((h, 1), np.uint8), index]).tobytes()
    out = b"\x89PNG\r\n\x1a\n" + chunk(b"IHDR", struct.pack(">IIBBBBB", w, h, bits, 3, 0, 0, 0))
    out += chunk(b"PLTE", table.tobytes())
    if alpha is not None:
        out += chunk(b"tRNS", b"\0")
    path = Path(path)
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes(out + chunk(b"IDAT", zlib.compress(lines, 9)) + chunk(b"IEND", b""))


def lzw(index, bits):
    """GIF's variable-width codes for one frame."""
    clear, stop = 1 << bits, (1 << bits) + 1
    table, width, out, held, count = {}, bits + 1, bytearray(), 0, 0

    def put(code):
        nonlocal held, count
        held |= code << count
        count += width
        while count >= 8:
            out.append(held & 255)
            held >>= 8
            count -= 8
    put(clear)
    after, prefix = stop + 1, None
    for value in index:
        if prefix is None:
            prefix = value
            continue
        key = prefix << 8 | value
        if key in table:
            prefix = table[key]
            continue
        put(prefix)
        table[key] = after
        if after == 1 << width and width < 12:
            width += 1
        after += 1
        if after == 4096:
            put(clear)
            table, width, after = {}, bits + 1, stop + 1
        prefix = value
    put(prefix)
    put(stop)
    if count:
        out.append(held & 255)
    return bytes(out)


def save_gif(path, frames, delays):
    """Looping GIF from RGB frames. Each frame stores only the box that changed.

    delays are in hundredths of a second.
    """
    table, index = indexed(np.concatenate(frames))
    stack = index.reshape(len(frames), *frames[0].shape[:2])
    _, h, w = stack.shape
    bits = max(2, int(np.ceil(np.log2(len(table) + 1))))
    if bits > 8:
        raise ValueError("Leave one palette entry for transparency")
    still = len(table)
    colors = np.zeros((1 << bits, 3), np.uint8)
    colors[:still] = table
    out = b"GIF89a" + struct.pack("<HHBBB", w, h, 0xF0 | bits-1, 0, 0) + colors.tobytes()
    out += b"\x21\xff\x0bNETSCAPE2.0\x03\x01\0\0\0"
    for i, frame in enumerate(stack):
        box = (slice(0, h), slice(0, w))
        if i:
            moved = frame != stack[i-1]
            rows, cols = np.flatnonzero(moved.any(1)), np.flatnonzero(moved.any(0))
            if len(rows):
                box = (slice(rows[0], rows[-1]+1), slice(cols[0], cols[-1]+1))
            else:
                box = (slice(0, 1), slice(0, 1))
            frame = np.where(moved, frame, still)
        part = frame[box]
        data = lzw(part.reshape(-1).tolist(), bits)
        out += b"\x21\xf9\x04" + struct.pack("<BHBB", 5 if i else 4, delays[i], still, 0)
        out += b"\x2c" + struct.pack("<HHHHB", box[1].start, box[0].start, part.shape[1], part.shape[0], 0)
        out += bytes([bits]) + b"".join(bytes([len(data[k:k+255])]) + data[k:k+255]
                                       for k in range(0, len(data), 255)) + b"\0"
    Path(path).write_bytes(out + b";")


# Colour ----------------------------------------------------------------------
def save_soft(path, rgb, alpha):
    """Full-colour PNG with a smooth outline. alpha runs from 0 to 1."""
    def chunk(kind, body):
        return struct.pack(">I", len(body)) + kind + body + struct.pack(">I", zlib.crc32(kind + body))
    clear = np.clip(np.round(alpha*255), 0, 255).astype(np.uint8)
    image = np.dstack([np.clip(np.round(rgb), 0, 255).astype(np.uint8)*(clear > 0)[..., None], clear])
    h, w = clear.shape
    lines = np.hstack([np.zeros((h, 1), np.uint8), image.reshape(h, -1)]).tobytes()
    Path(path).write_bytes(b"\x89PNG\r\n\x1a\n" + chunk(b"IHDR", struct.pack(">IIBBBBB", w, h, 8, 6, 0, 0, 0))
                           + chunk(b"IDAT", zlib.compress(lines, 9)) + chunk(b"IEND", b""))


def masthead_palette():
    """The masthead's own colours, without the pure ones of its window icon."""
    colors = np.unique(read_png(MASTHEAD)[::2, ::2, :3].reshape(-1, 3), axis=0)
    flat = {(0, 0, 255), (0, 255, 255), (255, 255, 0), (128, 0, 0), (0, 128, 128),
            (128, 128, 0), (0, 0, 128), (145, 189, 19)}
    return np.array([c for c in colors if tuple(c.tolist()) not in flat])


def ramp(t, stops):
    at = [s[0] for s in stops]
    return np.stack([np.interp(t, at, [s[1][k] for s in stops]) for k in range(3)], -1)


# Matte toy colours. docs/viewer.js shows the same ones on the website.
TOYS = {"tray": "#33446f", "blue": "#2f62dc", "yellow": "#ffc226", "red": "#e5402f", "teal": "#1fb8a2",
        "sky": "#35b4e6", "green": "#7dc142", "purple": "#8157cf", "pink": "#f0648c", "orange": "#e29a45", "white": "#f4f6f8"}
TABLE = [(0, (219, 231, 240)), (.6, (240, 245, 247)), (1, (221, 230, 237))]


def palette():
    """A spread of the masthead's colours, then light and shade for each toy and for the pale table.

    The steps between shades are wide on purpose. That gap is what makes the dither show.
    """
    sky = masthead_palette().astype(float)
    picks, gap = [0], ((sky - sky[0])**2).sum(1)
    while len(picks) < 64:
        picks.append(int(gap.argmax()))
        gap = np.minimum(gap, ((sky - sky[picks[-1]])**2).sum(1))
    toys = [np.array(list(bytes.fromhex(c[1:])), float) for c in TOYS.values()]
    shades = [c*k for c in toys for k in (.3, .5, .75, 1)] + [c + (255-c)*.4 for c in toys]
    shades += [toys[0]*k for k in (.6, 1.2)]
    table = ramp(np.linspace(0, 1, 5), [(0, (148, 166, 184)), (.5, (205, 217, 227)), (1, (243, 247, 249))])
    return np.unique(np.concatenate([sky[picks], shades, table]).round().astype(np.uint8), axis=0)


PALETTE = palette()
BAYER = np.array([[0, 8, 2, 10], [12, 4, 14, 6], [3, 11, 1, 9], [15, 7, 13, 5]])
EYE = np.sqrt(np.array([.30, .50, .20]))
_known = {}


def nearest(colors):
    """Closest palette entry, remembered on a seven-bit cube."""
    k = np.clip(colors, 0, 255).astype(np.int32) >> 1
    keys, index = np.unique(k[:, 0] << 14 | k[:, 1] << 7 | k[:, 2], return_inverse=True)
    fresh = np.array([x for x in keys.tolist() if x not in _known], int)
    for start in range(0, len(fresh), 4096):
        part = fresh[start:start+4096]
        cube = np.stack([part >> 14, part >> 7 & 127, part & 127], 1)*2 + 1
        best = (((cube[:, None] - PALETTE[None])*EYE)**2).sum(-1).argmin(1)
        _known.update(zip(part.tolist(), best.tolist()))
    return np.array([_known[x] for x in keys.tolist()])[index]


def dither(rgb, strength=1., steps=16):
    """Ordered dither in which each pixel picks from candidates of the same mean colour."""
    h, w = rgb.shape[:2]
    want, error, picks = rgb.reshape(-1, 3).astype(float), 0, []
    for _ in range(steps):
        pick = nearest(want + error*strength)
        picks.append(pick)
        error = error + want - PALETTE[pick]
    picks = np.stack(picks, 1)
    light = (PALETTE*(.299, .587, .114)).sum(-1)
    picks = np.take_along_axis(picks, np.argsort(light[picks], 1, kind="stable"), 1)
    y, x = np.mgrid[:h, :w]
    cell = BAYER[y & 3, x & 3].reshape(-1)*steps//16
    return PALETTE[picks[np.arange(h*w), cell]].reshape(h, w, 3).astype(np.uint8)


GRAIN = 6                 # gap between the shades of the website's pictures. Near 40 it reads as dots


def stipple(rgb, step=GRAIN):
    """A fine ordered dither, one picture pixel to a dot. Each channel keeps a few even levels, so the hue never shifts."""
    h, w = rgb.shape[:2]
    y, x = np.mgrid[:h, :w]
    lift = (BAYER[y & 3, x & 3] + .5)/16
    return np.clip(np.floor(rgb/step + lift[..., None])*step, 0, 255).astype(np.uint8)


# Scene -----------------------------------------------------------------------
SKY = [(0, (1, 12, 83)), (.08, (3, 26, 96)), (.16, (3, 39, 110)), (.27, (4, 56, 129)), (.35, (5, 71, 139)),
       (.46, (5, 90, 149)), (.54, (8, 105, 156)), (.65, (18, 124, 168)), (.77, (30, 131, 171)),
       (.88, (60, 145, 177)), (.96, (73, 149, 178)), (1, (80, 151, 180))]
PALE = [(0, (119, 143, 169)), (.3, (117, 141, 166)), (.55, (108, 137, 163)), (.75, (107, 139, 166)),
        (.9, (110, 150, 182)), (1, (120, 158, 187))]
DEEP = [(0, (114, 138, 164)), (.3, (104, 127, 150)), (.42, (95, 119, 144)), (.55, (76, 104, 130)),
        (.75, (50, 82, 109)), (.9, (37, 70, 102)), (1, (28, 63, 95))]


def scene(w, h, floor=.624, lift=.078, tile=1.44, centre=None, fine=4):
    """The masthead's sky and checkerboard for any size of picture.

    floor is where the tiles begin and lift how far above it they vanish, both
    as parts of the height. tile is their width next to their depth on the picture.
    """
    start = round(h*floor)
    horizon = start - h*lift
    out = np.zeros((h, w, 3))
    out[:start] = ramp((np.arange(start) + .5)/start, SKY)[:, None]
    y = (np.arange((h-start)*fine) + .5)/fine + start - horizon
    x = (np.arange(w*fine) + .5)/fine - (w/2 if centre is None else centre)
    depth = 5*(h-horizon)/y
    light = (np.floor(x[None]/(tile*y[:, None])) + np.floor(depth)[:, None]).astype(int) & 1
    near = np.clip(y/(h-horizon), 0, 1)
    colors = np.where(light[..., None] == 1, ramp(near, PALE)[:, None], ramp(near, DEEP)[:, None])
    out[start:] = colors.reshape(h-start, fine, w, fine, 3).mean((1, 3))
    return out


def table(w, h, floor=.62):
    """The pale set behind the toys, with a faint tiled floor. The website's 3D view looks the same."""
    out = np.repeat(ramp((np.arange(h) + .5)/h, TABLE)[:, None], w, 1)
    start, fine = round(h*floor), 4
    y = (np.arange((h-start)*fine) + .5)/fine + h*.06
    x = (np.arange(w*fine) + .5)/fine - w/2
    tiles = (np.floor(x[None]/(1.1*y[:, None])) + np.floor(3.2*h*.44/y)[:, None]).astype(int) & 1
    ink = (tiles*(y/y[-1])[:, None]).reshape(h-start, fine, w, fine).mean((1, 3))
    out[start:] -= ink[..., None]*(26, 20, 15)
    return out


def shrink(rgba, k):
    """Average a render down to art pixels. Returns premultiplied colour and alpha."""
    p = rgba.astype(float)/255
    p[..., :3] *= p[..., 3:]
    h, w = p.shape[0]//k, p.shape[1]//k
    return p[:h*k, :w*k].reshape(h, k, w, k, 4).mean((1, 3))


def over(back, front):
    return back*(1 - front[..., 3:]) + front[..., :3]*255


def grow(a, k=2):
    return np.repeat(np.repeat(a, k, 0), k, 1)


# Lettering -------------------------------------------------------------------
# Drawn for this project in the manner of the masthead's title bar. One row per
# pixel from the cap line down to the baseline, then any descender.
GLYPHS = {
    "A": "...#... ...#... ..#.#.. ..#.#.. .#...#. .#...#. .#####. #.....# #.....#",
    "B": "#####. #....# #....# #....# #####. #....# #....# #....# #####.",
    "C": "..###.. .#...#. #.....# #...... #...... #...... #.....# .#...#. ..###..",
    "D": "#####.. #....#. #.....# #.....# #.....# #.....# #.....# #....#. #####..",
    "E": "###### #..... #..... #..... #####. #..... #..... #..... ######",
    "F": "###### #..... #..... #..... #####. #..... #..... #..... #.....",
    "G": "..###.. .#...#. #.....# #...... #...... #..#### #.....# .#...## ..###.#",
    "H": "#.....# #.....# #.....# #.....# ####### #.....# #.....# #.....# #.....#",
    "I": "# # # # # # # # #",
    "J": "....# ....# ....# ....# ....# ....# #...# #...# .###.",
    "K": "#....# #...#. #..#.. #.#... ##.... #.#... #..#.. #...#. #....#",
    "L": "#.... #.... #.... #.... #.... #.... #.... #.... #####",
    "M": "#.....# #.....# ##...## ##...## #.#.#.# #.#.#.# #..#..# #.....# #.....#",
    "N": "#.....# ##....# #.#...# #.#...# #..#..# #...#.# #...#.# #....## #.....#",
    "O": "..###.. .#...#. #.....# #.....# #.....# #.....# #.....# .#...#. ..###..",
    "P": "######. #.....# #.....# #.....# ######. #...... #...... #...... #......",
    "Q": "..###.. .#...#. #.....# #.....# #.....# #..#..# #...#.# .#...#. ..###.#",
    "R": "######. #.....# #.....# #.....# ######. #...#.. #....#. #....#. #.....#",
    "S": ".####. #....# #..... #..... .####. .....# .....# #....# .####.",
    "T": "####### ...#... ...#... ...#... ...#... ...#... ...#... ...#... ...#...",
    "U": "#.....# #.....# #.....# #.....# #.....# #.....# #.....# .#...#. ..###..",
    "V": "#.....# #.....# #.....# .#...#. .#...#. .#...#. ..#.#.. ..#.#.. ...#...",
    "W": "#....#....# #....#....# #....#....# .#..#.#..#. .#..#.#..#. .#..#.#..#. ..##...##.. ..#.....#.. ..#.....#..",
    "X": "#.....# .#...#. .#...#. ..#.#.. ...#... ..#.#.. .#...#. .#...#. #.....#",
    "Y": "#.....# .#...#. .#...#. ..#.#.. ...#... ...#... ...#... ...#... ...#...",
    "Z": "####### .....#. ....#.. ....#.. ...#... ..#.... ..#.... .#..... #######",
    "a": "..... ..... .###. #...# ....# .#### #...# #..## .##.#",
    "b": "#.... #.... #.##. ##..# #...# #...# #...# ##..# #.##.",
    "c": "..... ..... .###. #...# #.... #.... #.... #...# .###.",
    "d": "....# ....# .##.# #..## #...# #...# #...# #..## .##.#",
    "e": "..... ..... .###. #...# #...# ##### #.... #...# .###.",
    "f": "..# .#. ### .#. .#. .#. .#. .#. .#.",
    "g": "..... ..... .##.# #..## #...# #...# #...# #..## .##.# ....# #...# .###.",
    "h": "#.... #.... #.##. ##..# #...# #...# #...# #...# #...#",
    "i": "# . # # # # # # #",
    "j": ".# .. .# .# .# .# .# .# .# .# .# #.",
    "k": "#.... #.... #...# #..#. #.#.. ##... #.#.. #..#. #...#",
    "l": "# # # # # # # # #",
    "m": "......... ......... #.##..##. ##..##..# #...#...# #...#...# #...#...# #...#...# #...#...#",
    "n": "..... ..... #.##. ##..# #...# #...# #...# #...# #...#",
    "o": "..... ..... .###. #...# #...# #...# #...# #...# .###.",
    "p": "..... ..... #.##. ##..# #...# #...# #...# ##..# #.##. #.... #.... #....",
    "q": "..... ..... .##.# #..## #...# #...# #...# #..## .##.# ....# ....# ....#",
    "r": "... ... #.# ##. #.. #.. #.. #.. #..",
    "s": "..... ..... .###. #...# #.... .###. ....# #...# .###.",
    "t": ".#. .#. ### .#. .#. .#. .#. .#. ..#",
    "u": "..... ..... #...# #...# #...# #...# #...# #..## .##.#",
    "v": "..... ..... #...# #...# #...# .#.#. .#.#. ..#.. ..#..",
    "w": "......... ......... #...#...# #...#...# #...#...# .#.#.#.#. .#.#.#.#. ..#...#.. ..#...#..",
    "x": "..... ..... #...# #...# .#.#. ..#.. .#.#. #...# #...#",
    "y": "..... ..... #...# #...# #...# .#.#. .#.#. ..#.. ..#.. ..#.. .#... .#...",
    "z": "..... ..... ##### ....# ...#. ..#.. .#... #.... #####",
    "0": ".###. #...# #...# #...# #...# #...# #...# #...# .###.",
    "1": "..#.. ###.. ..#.. ..#.. ..#.. ..#.. ..#.. ..#.. #####",
    "2": ".###. #...# ....# ....# ...#. ..#.. .#... #.... #####",
    "3": ".###. #...# ....# ....# ..##. ....# ....# #...# .###.",
    "4": "....#. ...##. ..#.#. ..#.#. .#..#. #...#. ###### ....#. ....#.",
    "5": "##### #.... #.... ####. #...# ....# ....# #...# .###.",
    "6": ".###. #...# #.... #.... ####. #...# #...# #...# .###.",
    "7": "##### ....# ....# ...#. ...#. ..#.. ..#.. .#... .#...",
    "8": ".###. #...# #...# #...# .###. #...# #...# #...# .###.",
    "9": ".###. #...# #...# #...# .#### ....# ....# #...# .###.",
    ".": ". . . . . . . . #", ",": ".. .. .. .. .. .. .. .. .# #.",
    ":": ". . . # . . . . #", ";": ".. .. .. .# .. .. .. .. .# #.",
    "!": "# # # # # # # . #", "?": ".###. #...# ....# ....# ...#. ..#.. ..#.. ..... ..#..",
    "'": "# # #", "\u2019": ".# .# #.", '"': "#.# #.# #.#", "-": "... ... ... ... ... ###",
    "\u2013": "..... ..... ..... ..... ..... #####", "+": "..... ..... ..#.. ..#.. ##### ..#.. ..#..",
    "=": "..... ..... ..... ##### ..... #####", "\u00d7": "..... ..... ..... #...# .#.#. ..#.. .#.#. #...#",
    "\u00b7": ". . . . #", "/": "...# ...# ...# ..#. ..#. .#.. .#.. #... #...",
    "(": "..# .#. .#. #.. #.. #.. #.. #.. .#. .#. ..#", ")": "#.. .#. .#. ..# ..# ..# ..# ..# .#. .#. #..",
    "[": "## #. #. #. #. #. #. #. #. #. ##", "]": "## .# .# .# .# .# .# .# .# .# ##",
    "&": "..##... .#..#.. .#..#.. ..##... .##.... #..#.#. #...#.. #..##.. .##..#.",
    "%": ".#....#. #.#..#.. #.#.#... .#..#... ...#.... ...#..#. ..#..#.# .#...#.# .#....#.",
    "#": "..#.#. ..#.#. ###### .#.#.. .#.#.. .#.#.. ###### #.#... #.#...",
    "*": "..... #.#.# .###. ##### .###. #.#.#", "<": "..... ..... ...#. ..#.. .#... #.... .#... ..#.. ...#.",
    ">": "..... ..... .#... ..#.. ...#. ....# ...#. ..#.. .#...", "_": "..... ..... ..... ..... ..... ..... ..... ..... ..... #####",
    "\u2026": "..... ..... ..... ..... ..... ..... ..... ..... #.#.#",
    "\u2190": "........ ........ ..#..... .##..... ######## .##..... ..#.....",
    "\u2192": "........ ........ .....#.. .....##. ######## .....##. .....#..",
}


# The website's button symbols, kept in the same font at private code points.
SYMBOLS = {
    "link": "......###. .....#...# ....#.#..# ...#.#...# ..#.#.###. .###.#.#.. #...#.#... #..#.#.... #...#..... .###......",
    "out": "...####### .....##### ......#### .....##### ....###.## ...###...# ..###..... .###...... ###....... .#........",
    "minus": ".......... .......... .......... .......... .########. .########.",
    "plus": ".......... ....##.... ....##.... ....##.... .########. .########. ....##.... ....##.... ....##....",
    "top": "########## #...##...# #...##...# #...##...# ########## ########## #...##...# #...##...# #...##...# ##########",
    "home": "....##.... ...####... ..######.. .########. ########## .##....##. .##....##. .##.##.##. .##.##.##. .##.##.##.",
    "back": "##......## ##....#### ##..###### ########## ########## ##..###### ##....#### ##......##",
    "next": "##......## ####....## ######..## ########## ########## ######..## ####....## ##......##",
    "again": "...#####.. ..##...##. .##.....## .#....#### .#.....##. .#......#. .##....... ..##...##. ...#####..",
    "dice": "########## #........# #.##..##.# #.##..##.# #........# #........# #.##..##.# #.##..##.# #........# ##########",
    "save": "....##.... ....##.... ....##.... .########. ..######.. ...####... ....##.... #........# #........# ##########",
    "play": "##........ ####...... ######.... ########.. ########## ########.. ######.... ####...... ##........",
    "pause": "###..###.. ###..###.. ###..###.. ###..###.. ###..###.. ###..###.. ###..###.. ###..###.. ###..###..",
    "print": "..######.. ..#....#.. ..#....#.. ########## #........# #......#.# #........# ########## ..#....#.. ..######..",
    "open": "####...... #...####.. #......#.. #..####### #.#.....#. ##.....#.. #######...",
}
GLYPHS.update({chr(0xE000 + i): rows for i, rows in enumerate(SYMBOLS.values())})


def glyph(char):
    rows = GLYPHS[char].split()
    return np.array([[c == "#" for c in row] for row in rows])


def letters(text, bold=True):
    """Mask of a line of text, twelve pixels tall with the baseline under row 8."""
    out, at = np.zeros((12, 1), bool), 0
    for char in text:
        if char == " ":
            at += 4
            continue
        g = glyph(char)
        if bold:
            g = np.pad(g, ((0, 0), (0, 1))) | np.pad(g, ((0, 0), (1, 0)))
        need = at + g.shape[1]
        if out.shape[1] < need:
            out = np.pad(out, ((0, 0), (0, need - out.shape[1])))
        out[:len(g), at:need] |= g
        at = need + 1
    return out


def write(image, text, x, y, color, bold=True):
    """Put text on an image with its cap line at y. Returns the width."""
    mask = letters(text, bold)
    h, w = mask.shape
    image[y:y+h, x:x+w][mask] = color
    return w


# Window ----------------------------------------------------------------------
CUBE = """
.......###........
.....##www##......
...##wwwwwww##....
..#wwwcccccccc#...
..#tcc###ccc###...
..#tccttt###b.#...
..#tcctttt#bb.#...
..#tcctttt#bb.#...
..####tttt#bb.#...
..#yyy###t#b.##...
..#yyyyoo####.....
..#yyyyoo#r#......
...##yyoo#........
.....##o#.........
.......#.........."""
CUBE_COLORS = {"#": (0, 0, 0), "w": (255, 255, 255), "c": (0, 255, 255), "t": (0, 128, 128),
               "b": (0, 0, 255), "y": (255, 255, 0), "o": (128, 128, 0), "r": (128, 0, 0)}
MINIMIZE = ["", "", "", "", "", "", "", "", "######", "######"]
MAXIMIZE = ["", "", "#########", "#########"] + ["#.......#"]*5 + ["#########"]
CLOSE = ["", "", "##....##", ".##..##.", "..####..", "...##...", "..####..", ".##..##.", "##....##"]


def stamp(image, rows, x, y, colors):
    for j, row in enumerate(rows):
        for i, c in enumerate(row):
            if c in colors:
                image[y+j, x+i] = colors[c]


def raised(image, x, y, w, h, face=FACE):
    """A raised button: white top left, grey then black at the bottom right."""
    image[y:y+h, x:x+w] = DARK
    image[y:y+h-1, x:x+w-1] = LIGHT
    image[y+1:y+h-1, x+1:x+w-1] = SHADE
    image[y+1:y+h-2, x+1:x+w-2] = face


def sunken(image, x, y, w, h):
    image[y:y+h, x:x+w] = LIGHT
    image[y:y+h-1, x:x+w-1] = SHADE
    image[y+1:y+h-1, x+1:x+w-1] = FACE


def window(picture, title, status=None):
    """Frame a picture exactly as the masthead is framed. status adds a line of text below."""
    ph, pw = picture.shape[:2]
    strip = 18 if status is not None else 0
    w, h = pw + 14, ph + 32 + strip
    out = np.zeros((h, w, 3), np.uint8)
    out[:] = FACE
    out[1, 1:w-2] = out[1:h-2, 1] = LIGHT
    out[h-2, 1:w-1] = out[1:h-1, w-2] = SHADE
    out[h-1] = out[:, w-1] = DARK
    out[3:21, 3:w-3] = BAR
    bottom = 25 + ph
    out[23:bottom+2, 5:w-5] = LIGHT
    out[23:bottom+1, 5:w-6] = SHADE
    out[24:bottom+1, 6:w-6] = FACE
    out[24:bottom, 6:w-7] = DARK
    out[25:bottom, 7:w-7] = picture
    stamp(out, CUBE.split(), 4, 5, CUBE_COLORS)
    write(out, title, 24, 7, LIGHT)
    for x, rows in ((w-55, MINIMIZE), (w-39, MAXIMIZE), (w-21, CLOSE)):
        raised(out, x, 5, 16, 14)
        stamp(out, rows, x+3, 6, {"#": DARK})
    if status is not None:
        sunken(out, 5, bottom+4, w-10, 16)
        write(out, status, 10, bottom+7, DARK, bold=False)
    return out
