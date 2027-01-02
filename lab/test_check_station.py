"""Tests for the Lean audit that need no Lean installation."""
from pathlib import Path
from types import SimpleNamespace
from unittest import TestCase, main, mock
import re

import check_station as station


def answer(text, code=0):
    return mock.patch.object(station.subprocess, 'run', return_value=SimpleNamespace(
        returncode=code, stdout=text.encode()))


class Tables(TestCase):
    def test_every_file_is_audited(self):
        files = {file.stem for file in (station.ROOT / 'proofs').glob('*.lean')} | {'Puzzle'}
        self.assertEqual(files, set(station.every()))
        self.assertEqual(len(files), len(station.every()))
        elsewhere = [file for file in station.ROOT.glob('*.lean') if file.stem != 'Puzzle']
        self.assertEqual([], elsewhere)

    def test_listed_names_are_theorems(self):
        for module, claims in station.CLAIMS.items():
            found = station.theorems(station.read(module))
            self.assertEqual(len(claims), len(set(claims)), module)
            self.assertEqual([], [claim for claim in claims if f'{module}.{claim}' not in found], module)

    def test_no_key_is_written_twice(self):
        text = Path(station.__file__).read_text(encoding='utf-8')
        keys = re.findall(r"^    '(\w+)': \(", text[:text.index('\nDEPS = ')], re.M)
        self.assertEqual(sorted(set(keys)), sorted(keys))

    def test_dependencies_come_first(self):
        for module in station.every():
            order = station.needs(module)
            self.assertNotIn(module, order)
            for i, name in enumerate(order):
                self.assertTrue(set(station.needs(name)) <= set(order[:i]), (module, name))

    def test_imports_are_read_from_the_file(self):
        self.assertEqual(('GateTiming', 'GateParity', 'GateThreshold', 'GateBoundary'),
                         station.needs('GateLink'))
        self.assertEqual((), station.needs('GateTiming'))

    def test_no_file_skips_a_proof(self):
        banned = re.compile(r'\b(?:sorry|native_decide|axiom|unsafe|implemented_by)\b')
        for module in station.every():
            self.assertIsNone(banned.search(station.uncommented(station.read(module))), module)


class Reading(TestCase):
    def test_comments_are_dropped(self):
        text = '/- theorem a /- theorem b -/ theorem c -/\n-- theorem d\ntheorem e : True := trivial -- x\n'
        self.assertEqual(['e'], station.theorems(text))

    def test_names_follow_scopes(self):
        text = '\n'.join(('namespace A', 'section', 'variable (x : Nat)', '@[simp] private theorem p : True := by',
                          '  trivial', 'end', 'namespace B', 'protected theorem q.r (x : Nat) : True := trivial',
                          'end B', 'noncomputable section', 'theorem s : True := trivial', 'end', 'end A',
                          'theorem t: True := trivial'))
        self.assertEqual(['A.p', 'A.B.q.r', 'A.s', 't'], station.theorems(text))


class Reports(TestCase):
    SOURCE = 'namespace M\ntheorem a : True := trivial\nprivate theorem b : True := trivial\nend M\n'

    def run_check(self, text, code=0):
        with mock.patch.object(station, 'read', return_value=self.SOURCE), \
                mock.patch.dict(station.DEPS, {'M': ()}), \
                mock.patch.dict(station.CLAIMS, {'M': ('a',)}), answer(text, code) as run:
            result = station.check('lean', 'M')
        self.asked = run.call_args.kwargs['input'].decode()
        return result

    def test_standard_axioms_pass(self):
        out, used, count, problem, _ = self.run_check(
            "'M.a' depends on axioms: [propext,\n Quot.sound]\n"
            "'_private.0.M.b' does not depend on any axioms\n")
        self.assertEqual(({'propext', 'Quot.sound'}, 2, None), (used, count, problem))
        self.assertIn('#print axioms M.a\n', self.asked)
        self.assertIn('#print axioms M.b\n', self.asked)

    def test_a_skipped_proof_is_found(self):
        problem = self.run_check("'M.a' depends on axioms: [sorryAx]\n"
                                 "'M.b' does not depend on any axioms\n")[3]
        self.assertIn('sorryAx', problem)

    def test_a_missing_report_is_found(self):
        self.assertIn('M.b', self.run_check("'M.a' does not depend on any axioms\n")[3])

    def test_an_error_of_lean_is_found(self):
        self.assertIn('exit code 1', self.run_check('error', 1)[3])

    def test_dependencies_are_joined_without_their_headers(self):
        text = station.joined('BlockMinimum')
        self.assertEqual(0, len(station.HEADER.findall(text)))
        places = [text.index(f'namespace {name}') for name in ('BlockSize', 'BlockBuild', 'BlockMinimum')]
        self.assertEqual(sorted(places), places)


if __name__ == '__main__':
    main()
