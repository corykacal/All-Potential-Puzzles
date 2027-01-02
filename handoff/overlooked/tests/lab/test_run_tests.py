"""Checks of run_tests.py on a small made-up repository. Run with python -B lab/test_run_tests.py."""
import contextlib
import io
import shutil
import tempfile
import time
import unittest
from pathlib import Path
from unittest import mock

try:
    from . import run_tests
except ImportError:
    import run_tests

CASE = "import unittest\nclass T(unittest.TestCase):\n    def test_a(self): self.assertEqual({}, 1)\n"
FILES = {
    "test_good.py": "print('fine')",
    "lab/test_bad.py": CASE.format(2) + "if __name__ == '__main__': unittest.main()",
    "lab/test_no_start.py": CASE.format(2),  # started directly it would run nothing and pass
    "lab/test_empty.py": "import unittest\nif __name__ == '__main__': unittest.main()",
    "lab/test_slow.py": "import subprocess, sys\nsubprocess.run([sys.executable, '-c', "
                        "'import time; time.sleep(4); open(\"late\", \"w\")'])",
    "lab/test_package.py": "import z3",
    "lab/test_own_module.py": "import renamed_tool",
    "lab/fit_test.js": "", "lab/tool.py": "", "handoff/a/test_copy.py": "", "node_modules/a/test.js": "",
    "tests/a.test.js": "require('node:assert').equal(1, 1)",
    "test_b.js": "const test = require('node:test');\ntest('adds up', () => { throw Error('two is not one'); });",
    "test_c.js": "require('manifold-3d')",
}


class RunTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        folder = tempfile.TemporaryDirectory()
        cls.addClassCleanup(folder.cleanup)
        cls.root = Path(folder.name)
        for name, text in FILES.items():
            path = cls.root / name
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(text, encoding="utf-8")

    def status(self, name, limit=60):
        return run_tests.run(name, limit, self.root)[1:4:2]

    def test_find(self):
        everything = run_tests.find(root=self.root)
        self.assertEqual(everything, sorted(f for f in FILES if "test_" in f and not f.startswith("handoff")) + ["tests/a.test.js"])
        self.assertEqual(run_tests.find(kind="js", root=self.root), ["test_b.js", "test_c.js", "tests/a.test.js"])
        self.assertEqual(run_tests.find(["bad", "good"], root=self.root), ["lab/test_bad.py", "test_good.py"])
        self.assertEqual(run_tests.find(["lab\\test_bad"], "js", self.root), [])
        self.assertEqual(run_tests.find(["handoff/"], root=self.root), ["handoff/a/test_copy.py"])

    def test_python(self):
        self.assertEqual(self.status("test_good.py"), ("pass", ""))
        self.assertEqual(self.status("lab/test_bad.py"), ("FAIL", "exit code 1"))
        self.assertEqual(self.status("lab/test_no_start.py"), ("FAIL", "exit code 1"))
        self.assertEqual(self.status("lab/test_empty.py"), ("FAIL", "ran no test"))
        self.assertEqual(self.status("lab/test_own_module.py"), ("FAIL", "exit code 1"))

    def test_missing_package(self):
        lost = "Traceback\nModuleNotFoundError: No module named 'z3'\n"
        self.assertEqual(run_tests.missing("lab/test_package.py", lost), "Python package z3-solver")
        # An error inside a run that went on is a failure, whatever its cause.
        self.assertEqual(run_tests.missing("lab/test_package.py", lost + "FAILED (errors=1)"), "")

    def test_time_limit_also_stops_what_the_test_started(self):
        self.assertEqual(self.status("lab/test_slow.py", 1), ("FAIL", "passed the limit of 1 s"))
        time.sleep(4)
        self.assertFalse((self.root / "late").exists())

    @unittest.skipUnless(shutil.which("node"), "needs Node")
    def test_node(self):
        self.assertEqual(self.status("tests/a.test.js"), ("pass", ""))
        self.assertEqual(self.status("test_c.js"), ("not run", "needs Node package manifold-3d"))
        result = run_tests.run("test_b.js", 60, self.root)
        self.assertEqual(result[1], "FAIL")
        self.assertIn("two is not one", "\n".join(run_tests.gist(result[4])))

    def test_summary(self):
        results = {"a.py": ("FAIL", "exit code 1"), "b.py": ("not run", "needs Node"), "c.py": ("pass", "")}
        fake = lambda path, limit: (path, results[path][0], 0.0, results[path][1], "AssertionError: 1 != 2")
        for names, code in [("abc", 1), ("bc", 0)]:
            said = io.StringIO()
            with mock.patch.object(run_tests, "find", return_value=[n + ".py" for n in names]), \
                    mock.patch.object(run_tests, "run", fake), contextlib.redirect_stdout(said):
                self.assertEqual(run_tests.main([]), code)
            self.assertIn(f"1 passed, {code} failed, 1 not run.", said.getvalue())
            self.assertIn("Not run:\n   b.py: needs Node", said.getvalue())


if __name__ == "__main__":
    unittest.main()
