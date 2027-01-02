"""Tests for the axiom report and the build file that need no Lean installation."""
from types import SimpleNamespace
from unittest import TestCase, main, mock
import re

import axioms
import check_station as station


class Build(TestCase):
    def test_joined_files_agree_with_the_station(self):
        text = (station.ROOT / 'lakefile.lean').read_text(encoding='utf-8')
        table = text[text.index(':= #[') + 5:text.index('\n]')]
        found = {name: tuple(re.findall(r'`(\w+)', needs))
                 for name, needs in re.findall(r'\(`(\w+), #\[([^\]]*)\]\)', table)}
        self.assertEqual(station.DEPS, found)

    def test_joined_files_have_no_local_imports(self):
        for module in station.DEPS:
            local = [name for name in station.IMPORT.findall(station.read(module))
                     if station.path(name).is_file()]
            self.assertEqual([], local, module)

    def test_lean_version(self):
        text = (station.ROOT / 'lean-toolchain').read_text(encoding='utf-8')
        self.assertEqual('leanprover/lean4:v4.12.0', text.strip())


class Names(TestCase):
    def test_every_main_theorem_exists(self):
        for module, mains in axioms.rows().items():
            full, missing = axioms.resolve(module, mains)
            self.assertEqual([], missing, module)
            self.assertTrue(full, module)

    def test_a_row_may_leave_out_the_namespace(self):
        self.assertEqual((['BlindTilt.Box.sharp'], []), axioms.resolve('BlindTilt', ['sharp']))
        self.assertEqual(['TapeAction.Orbit.commute', 'TapeAction.Torus.commute'],
                         axioms.resolve('TapeAction', ['commute'])[0])

    def test_a_missing_theorem_is_reported(self):
        self.assertEqual(([], ['no_such_name']), axioms.resolve('BlindTilt', ['no_such_name']))


class Reports(TestCase):
    def run_audit(self, text, code=0):
        answer = SimpleNamespace(returncode=code, stdout=text.encode())
        with mock.patch.object(axioms.subprocess, 'run', return_value=answer):
            return axioms.audit('lean', 'BlindTilt', ['sharp'])

    def test_standard_axioms_pass(self):
        lines, problems = self.run_audit("'BlindTilt.Box.sharp' depends on axioms: [propext,\n Quot.sound]\n")
        self.assertEqual((1, []), (len(lines), problems))

    def test_a_skipped_proof_is_found(self):
        self.assertIn('sorryAx', self.run_audit("'BlindTilt.Box.sharp' depends on axioms: [sorryAx]\n")[1][0])

    def test_a_missing_report_is_found(self):
        self.assertEqual(1, len(self.run_audit('')[1]))

    def test_an_error_of_lean_is_found(self):
        self.assertEqual(2, len(self.run_audit('unknown constant', 1)[1]))


if __name__ == '__main__':
    main()
