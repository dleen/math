"""Check the exact isobaric multiplicities and the submitted source manifest."""

import argparse
from collections import Counter
from fractions import Fraction
import gzip
import hashlib
from pathlib import Path

from hodge import inclusion, recurrence
from suppliers import EXCEPTIONAL, ROOT, binary_tables, pair, read_index, support

N, D = 925, 1874
PROFILE = ROOT / "profile-925-1874.tsv.gz"
MANIFEST = ROOT / "profile-925-1874.sources.tsv"
EXPANDED_SHA256 = "5f469f23a6e3ec47bca0d2faf4f4447d2d5d82910190f90ae8318f9147e54d29"


def verify(manifest, write_manifest):
    totals, references = read_index()
    expected = recurrence(N, D)
    assert expected == inclusion(N, D)
    profile = {}
    used = Counter()
    with gzip.open(PROFILE, "rt", encoding="ascii") as data:
        for line in data:
            raw, amount = line.rstrip("\n").split("\t")
            weights, amount = support(raw), int(amount)
            assert 2 <= len(weights) <= 6 and weights not in profile and amount > 0
            profile[weights] = amount
            for i in weights:
                assert i in expected
                used[i] += amount
    for i, multiplicity in expected.items():
        residual = multiplicity - used[i]
        assert residual >= 0
        if residual:
            assert i not in EXCEPTIONAL, i
            profile[(i,)] = residual
            used[i] += residual
    assert dict(used) == expected and len(used) == 462 and all(used.values())
    assert 2 * sum(used.values()) == ((D - 1) ** N - (D - 1)) // D
    assert len(profile) == 513 and max(map(len, profile)) == 6
    ordered = sorted(profile)
    expanded = "".join(",".join(map(str, f)) + f" {profile[f]}\n" for f in ordered)
    digest = hashlib.sha256(expanded.encode("ascii")).hexdigest()
    assert digest == EXPANDED_SHA256

    required = {f for f in ordered if len(f) > 1 and not (len(f) == 2 and pair(*f))}
    hits = {}
    for (name, _), (weights, count) in references.items():
        if name == "Table3" and weights in required:
            hits[weights] = (name, 0, count)
    for key, weights in binary_tables(totals):
        if weights in required and weights not in hits:
            published_weights, count = references[key]
            assert published_weights == weights
            hits[weights] = (*key, count)
    assert set(hits) == required
    sources = {}
    for f in ordered:
        if len(f) == 1:
            sources[f] = ("singleton", 0, "positive")
        elif len(f) == 2 and pair(*f):
            sources[f] = ("Table2", 0, "positive")
        else:
            sources[f] = hits[f]
    rows = ["\t".join((",".join(map(str, f)), *map(str, sources[f]))) for f in ordered]
    canonical = "".join(row + "\n" for row in rows).encode("ascii")
    if write_manifest:
        manifest.write_bytes(canonical)
    elif manifest.read_bytes() != canonical:
        raise ValueError(
            f"Source manifest disagrees with verified suppliers: {manifest}"
        )

    print("Expanded profile SHA-256", digest)
    print(
        "Ratio",
        Fraction(N * (D - 2), D),
        "bins",
        len(used),
        "genus",
        max(map(len, profile)),
        "supports",
        len(profile),
    )
    print(
        "Suppliers", dict(sorted(Counter(ref[0] for ref in sources.values()).items()))
    )
    print(
        "Exact Hodge recurrence, inclusion-exclusion, rank and source manifest verified"
    )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--manifest", type=Path, default=MANIFEST)
    parser.add_argument("--write-manifest", action="store_true")
    args = parser.parse_args()
    verify(args.manifest, args.write_manifest)
