"""Elaborate the two pinned definitions against our local RankFormula.

Only the definitions are taken from the challenge. The tmp file imports the
already built local module. This does not build the upstream proof.
"""

from hashlib import sha256
from pathlib import Path
import subprocess
import sys
import tempfile
from urllib.request import urlopen

REV = "25d68c071b4859f800ddbe07a3d51f37830104d2"
DIGEST = "425a08acce69b71b7892d93baa139fe2692015faf332540e750c0bddeb7059fa"
URL = f"https://raw.githubusercontent.com/openai/math/{REV}/lean/ComparatorChallenges/BSD.lean"
LEAN = Path(__file__).resolve().parents[2] / "lean"


def main():
    if len(sys.argv) > 1:
        data = Path(sys.argv[1]).read_bytes()
    else:
        with urlopen(URL, timeout=30) as r:
            data = r.read()
    if sha256(data).hexdigest() != DIGEST:
        raise SystemExit("Unexpected challenge contents")
    source = data.decode()
    definitions = source[
        source.index("namespace HasseWeil") : source.index("namespace Rat")
    ]
    test = (
        """import Langlands.SeamTwistRank
noncomputable section
"""
        + definitions
        + """
example (E : Affine ℚ) :
    NumberField.WeakBSD E ↔ Langlands.SeamTwistRank.RankFormula E := Iff.rfl

example (upstream : ∀ (E : Affine ℚ) [E.IsElliptic], NumberField.WeakBSD E) :
    ∀ E : Affine ℚ, E.IsElliptic → Langlands.SeamTwistRank.RankFormula E :=
  fun E h => @upstream E h
end WeierstrassCurve.Affine
"""
    )
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / "CompareBSD.lean"
        path.write_text(test)
        subprocess.run(
            ["lake", "env", "lean", "-DwarningAsError=true", str(path)],
            cwd=LEAN,
            check=True,
        )
    print("Rational BSD definitions and binder conversion match at", REV)


if __name__ == "__main__":
    main()
