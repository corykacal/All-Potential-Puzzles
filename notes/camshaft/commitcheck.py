# Unfinished draft, copied here automatically and not checked. The finished version, if there is one, is on the branch main.
# The index check on exactly what a commit would hold: HEAD plus the named files, whole from disk, and the given edits.
# py commitcheck.py file ... -- rowfile ; other threads' uncommitted edits on disk do not count
import sys, subprocess, io, pathlib, importlib
sys.path.insert(0, 'lab')
import index
ROOT = pathlib.Path(index.ROOT).resolve()
def git(*a): return subprocess.run(['git', *a], capture_output=True).stdout
cut = sys.argv.index('--') if '--' in sys.argv else len(sys.argv)
mine, rows = sys.argv[1:cut], sys.argv[cut+1:]
known = set(git('ls-tree', '-r', '--name-only', '-z', 'HEAD').decode('utf-8').split('\0')) | set(mine)
names = sorted(x for x in known if x)
cache = {}
def content(rel):
    if rel in cache: return cache[rel]
    s = io.open(rel, encoding='utf-8', newline='').read() if rel in mine else git('show', 'HEAD:' + rel).decode('utf-8')
    if rel == 'index/lean.csv':
        for r in rows:
            row = io.open(r, encoding='utf-8').read().strip(); key = row.split(',')[0]
            L = s.replace('\r\n', '\n').rstrip('\n').split('\n')
            L = [L[0]] + sorted([x for x in L[1:] if x.split(',')[0] != key] + [row], key=lambda x: x.split(',')[0].lower())
            s = '\n'.join(L) + '\n'
    cache[rel] = s.replace('\r\n', '\n'); return cache[rel]
P = type(ROOT)
def rel(p):
    try: return p.resolve().relative_to(ROOT).as_posix()
    except ValueError: return None
def read_text(self, encoding=None, errors=None, newline=None):
    r = rel(self); return content(r) if r in known else io.open(self, encoding=encoding or 'utf-8').read()
old_open = P.open
def popen(self, mode='r', *a, **k):
    r = rel(self)
    return io.StringIO(content(r).lstrip('\ufeff'), newline='') if r in known and 'b' not in mode else old_open(self, mode, *a, **k)
pathlib.Path.read_text = read_text; pathlib.Path.open = popen
old = index.tracked
def tracked():
    r = old(); t = type(r)
    return t(x for x in r if str(x).replace('\\', '/') in known and not str(x).replace('\\', '/').startswith('handoff/'))
index.tracked = tracked
sys.argv = ['index.py', '--check']
try: r = index.main()
except SystemExit as e: r = e.code
print('exit', r)
