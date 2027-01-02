"""The citation reader on good and bad ids, and the table against the notes."""
import unittest

if __package__:
    from . import citations as c
else:
    import citations as c


class Citations(unittest.TestCase):
    def test_reads_ids(self):
        for line, want in [
            ("[A](https://arxiv.org/pdf/2609.10461v2.pdf#page=3)", ["arXiv:2609.10461"]),
            ("https://arxiv.org/abs/math/9802092.", ["arXiv:math/9802092"]),
            ("arXiv 1810.05283, 1906.02807", ["arXiv:1810.05283", "arXiv:1906.02807"]),
            ("[R](https://doi.org/10.1016/S0024-3795(03)00483-X)", ["doi:10.1016/s0024-3795(03)00483-x"]),
            ("https://x.org/doi/full/10.1112/jlms.70062).", ["doi:10.1112/jlms.70062"]),
            ("https://doi.org/10.1111/0824-7935.00065", ["doi:10.1111/0824-7935.00065"]),
            ("https://d.de/LIPIcs.FUN.2022.6/LIPIcs.FUN.2022.6.pdf", ["doi:10.4230/lipics.fun.2022.6"]),
            ("https://www.sciencedirect.com/science/article/pii/001002858590009X)", ["pii:001002858590009X"]),
            ("a length of 1234.56789 mm", []),
        ]:
            self.assertEqual(c.find(line), (want, []), line)

    def test_finds_faults(self):
        for line in ["https://arxiv.org/abs/2413.01234", "https://arxiv.org/abs/2401.1234",
                     "https://arxiv.org/abs/1204.12345", "https://arxiv.org/abs/hello",
                     "https://arxiv.org/abs/math/9813001", "https://doi.org/11.1000/xyz"]:
            ids, faults = c.find(line)
            self.assertFalse(ids, line)
            self.assertEqual(len(faults), 1, line)

    def test_table_faults(self):
        row = dict(zip(c.COLUMNS, ["arXiv:2609.10461", "T", "A", "2026", "first page read"]))
        cited = {"arXiv:2609.10461": ["a.md:1"]}
        self.assertEqual(c.problems([row], cited), [])
        self.assertEqual(len(c.problems([row, row], cited)), 1)
        self.assertEqual(len(c.problems([dict(row, title="")], cited)), 1)
        self.assertEqual(len(c.problems([], cited)), 1)

    def test_repository(self):
        cited, faults = c.scan()
        self.assertEqual(faults + c.problems(c.table(), cited), [])


if __name__ == "__main__":
    unittest.main()
