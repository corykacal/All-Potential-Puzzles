"""Cutting, searching and links in lab/find.py, on small texts and on the library itself."""
import contextlib
import io
import sqlite3
import sys
import unittest
from argparse import Namespace
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import find

ANY = Namespace(kind=None, place=None, step=None, status=None, limit=10, budget=800, tag=None)
# Questions in a newcomer's words and a name or file that answers each.
ASKED = {
    "how many hidden bars do plain switches need": {"two_thirds_hidden", "hidden_two_thirds", "hidden_lean"},
    "two shortest solutions that are far apart": {"night_gap", "night_frame"},
    "does a small circuit give a small machine": {"circuit_machine", "compact_circuit", "compact_lean"},
    "one loose key for every puzzle": {"one_key", "universal_box", "One loose key"},
}


class Cutting(unittest.TestCase):
    def test_note(self):
        parts = list(find.cut("x/a.md", "# A\nhello\n\n## B\n```\n# not a heading\n```\n## C\nend"))
        self.assertEqual([p["title"] for p in parts], ["A", "A > B", "A > C"])
        self.assertEqual([(p["first"], p["last"]) for p in parts], [(1, 3), (4, 7), (8, 9)])

    def test_lean(self):
        text = "/-! Top. -/\n\n/-- Says\none. -/\ntheorem one : 1 = 1 := by\n  rfl\n\n/-\ntheorem ghost\n-/\ndef two := 2\n"
        parts = list(find.cut("proofs/T.lean", text))
        self.assertEqual([p["name"] for p in parts], ["T", "one", "two"])
        self.assertEqual(parts[1]["first"], 3)
        self.assertNotIn("rfl", parts[1]["body"])

    def test_every_line_of_a_long_note_is_kept(self):
        text = "# A\n" + "\n\n".join(f"word{i} " * 60 for i in range(40))
        parts = list(find.cut("x/a.md", text))
        self.assertGreater(len(parts), 3)
        self.assertEqual(parts[-1]["last"], len(text.splitlines()))
        for a, b in zip(parts, parts[1:]):
            self.assertEqual(a["last"] + 1, b["first"])


class Library(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.db = sqlite3.connect(":memory:", isolation_level=None)
        find.prepare(cls.db)
        find.refresh(cls.db)

    def test_second_refresh_reads_nothing(self):
        # Twice more, because a file may be saved while the test runs.
        self.assertIn(0, [find.refresh(self.db) for _ in range(3)])

    def test_questions_reach_their_answers(self):
        for question, answers in ASKED.items():
            hits = find.spread(find.search(self.db, question, ANY), 10)
            self.assertTrue(answers & {h["name"] for h in hits}, question)

    def test_line_numbers_open_the_right_entry(self):
        for name, path in self.db.execute("select name,path from parts where kind='claim' limit 50"):
            self.assertIn(name, {h["name"] for h in find.search(self.db, name, ANY)})
        h = find.search(self.db, "compact_topology", Namespace(**vars(ANY) | {"kind": ["theorem"]}))[0]
        self.assertTrue(find.text_of(h).startswith("### compact_topology"))

    def test_links_go_both_ways(self):
        with contextlib.redirect_stdout(io.StringIO()) as out:
            find.run_links(self.db, "compact_topology")
        above, below = out.getvalue().split("== Used")
        self.assertIn("compact_circuit", above)
        self.assertIn("compact_solid", below)

    def test_everyday_words_reach_an_entry_through_its_questions(self):
        hits = find.spread(find.search(self.db, "tip a tray to turn a part the right way without looking", ANY), 3)
        self.assertIn("sensorless_tray", {h["name"] for h in hits})

    def test_tags_narrow_and_are_known(self):
        known = set(find.FORMS + find.TOPICS + find.MEASURES + find.PURPOSES)
        for name, (_, tags) in find.asked().items():
            self.assertLessEqual(set(tags.split()), known, name)
        found = find.entries(self.db, Namespace(**vars(ANY) | {"tag": ["solver", "hidden"]}))
        self.assertTrue(found)
        self.assertTrue(all({"solver", "hidden"} <= set(h["tags"].split()) for h in found))

    def test_like_leaves_out_the_entry_itself(self):
        with contextlib.redirect_stdout(io.StringIO()) as out:
            find.run_like(self.db, "compact_topology", ANY)
        self.assertTrue(out.getvalue())
        self.assertNotIn("index/theorems.md:14 ", out.getvalue())

    def test_pack_stays_inside_its_budget(self):
        with contextlib.redirect_stdout(io.StringIO()) as out:
            find.run_pack(find.search(self.db, "hidden bars", ANY), ANY)
        self.assertLess(len(out.getvalue()) / 4, 900)


if __name__ == "__main__":
    unittest.main()
