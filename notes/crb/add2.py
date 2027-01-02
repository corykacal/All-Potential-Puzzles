# Unfinished draft, copied here automatically and not checked. The finished version, if there is one, is on the branch main.
p='lab/classic_rod_boxes.py'; t=open(p,encoding='utf-8').read()
t=t.replace('''    "bars": crossed_bars,
}
''','''    "bars": crossed_bars,
    "rings3s": lambda: small(rings(3, "Chinese rings, 3 rings"), "a b -c, a -b -d, -a -b d, b c -d",
                             [11, 6, 5, 1, 15, 2, 13, 0]),
    "slide22s": lambda: small(half22(), "-a -b, d -e, a b -c, c -d e",
                              [14, 6, 30, 25, 24, 26, 1, 0, 2, 5, 29, 13]),
    "railway": lambda: small(railway(), "-a -b, d -e, a b -c, c -d e",
                             [25, 1, 14, 2, 0, 6, 26, 24, 30, 13, 29, 5]),
    "rushs": lambda: small(
        rush_hour(), "d -g, -a b -e, a -c f, a -d f, a e -f, -b c -f, b -e f, b e -g, c -f g",
        [23, 31, 95, 55, 63, 127, 54, 62, 126, 7, 15, 79, 39, 47, 111, 5, 13, 37, 45, 19, 27, 91, 3,
         11, 75, 1, 9, 18, 2, 0, 52, 60, 124, 120]),
    "wolfs": lambda: small(wolf(), "a -b, b c -d, b -c d, c d -e, -c -d e",
                           [0, 23, 3, 27, 29, 1, 7, 31, 11, 28]),
    "barss": lambda: small(
        crossed_bars(), "-a b -c, a c -f, b -c f, -b -d -f, c -d e, d e -f, d -e f",
        [0, 1, 44, 24, 25, 57, 49, 2, 3, 60, 26, 27, 51, 6, 7, 52, 14, 15, 54, 30, 31, 55]),
}
''',1)
t=t.replace('''  python -B lab/classic_rod_boxes.py wolf       one box with its rules
''','''  python -B lab/classic_rod_boxes.py wolf       one box with its rules

Names that end in s are the same puzzles in the smallest code with one setting for each position
(`smallest`). Those codes need fewer parts, but a plate no longer stands for a part of the puzzle.
''',1)
open(p,'w',encoding='utf-8',newline='\n').write(t)
