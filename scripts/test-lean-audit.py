"""Exercise the real .olean reader on same-name replacements in isolation."""
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
import unittest

from core_obligations import compare, inspect_group


class InterfaceTests(unittest.TestCase):
    def read(self, source):
        lean = Path(os.environ["PACK_LEAN_BIN"]).resolve() / "lean"
        with TemporaryDirectory() as tmp:
            Path(tmp, "Fixture.lean").write_text(source)
            # The fixture must compile independently before the audit may reject it.
            subprocess.run([lean, "-o", "Fixture.olean", "Fixture.lean"], cwd=tmp, check=True)
            return inspect_group(lean, [tmp], {("Fixture", "checked")})

    def test_type_contract(self):
        original = self.read("theorem checked (p : Prop) : p → p := fun h => h")
        compare(original, self.read("theorem checked (q : Prop) : q → q := by intro h; exact h"))
        weakened = self.read("theorem checked (p : Prop) : False → p := False.elim")
        with self.assertRaisesRegex(ValueError, "proposition changed"):
            compare(original, weakened)

    def test_same_name_replacements(self):
        for bad, reason in [
            ("theorem checked : True := by trivial", "trivial proposition"),
            ("def checked : Nat := 0", "public theorem"),
            ("axiom extra : False\ntheorem checked : False := extra", "unexpected axiom"),
            ("/-\ntheorem checked : True := by trivial\n-/", "unique theorem"),
        ]:
            with self.subTest(reason=reason), self.assertRaisesRegex(RuntimeError, reason):
                self.read(bad)


if __name__ == "__main__":
    unittest.main()
