"""Read the compact positive supplier tables and audit the published originals."""

from bisect import bisect_right
from math import comb
import gzip
import hashlib
import re
import sys
import tarfile
from pathlib import Path

if sys.flags.optimize:
    raise RuntimeError("Certificate checks require Python assertions enabled")

ROOT = Path(__file__).resolve().parent
LIMIT = 109
EXCEPTIONAL = (1, 3, 5, 7, 9, 13)
PAIR_THRESHOLDS = ((37, 75), (41, 27), (21, 31), (25, 19), (21, 23), (21, 23))
TABLES = {
    name: dim // 2
    for dim in range(2, 17, 2)
    for name in (f"sympl_{dim}.txt", f"rapport_irr_sympl_{dim}.txt")
    if not name.startswith("rapport") or dim <= 12
}
TOTAL_POSITIVE = 2_654_881
RAW_ROW = re.compile(
    rb"(?:\((?P<short>[\d/, ]+)\):|\[(?P<long>[\d/, ]+)\]\s+)(?P<count>\d+)"
)
RAW_WEIGHT = re.compile(rb"(\d+)/2")


def pair(a, b):
    return (
        a in EXCEPTIONAL
        and b > a
        and b % 2 == 1
        and (
            b >= PAIR_THRESHOLDS[EXCEPTIONAL.index(a)][int(b % 4 == 3)]
            or (a, b) == (1, 67)
        )
    )


def support(raw):
    weights = tuple(map(int, raw.split(",")))
    assert weights == tuple(sorted(set(weights))) and all(
        i > 0 and i % 2 for i in weights
    )
    return weights


def read_index():
    totals = {}
    rows = {}
    for line in (ROOT / "supplier-rows.tsv").read_text(encoding="ascii").splitlines():
        kind, name, *fields = line.split("\t")
        if kind == "table":
            (count,) = map(int, fields)
            assert name not in totals and count > 0
            totals[name] = count
        else:
            assert kind == "row"
            position, raw, count = fields
            key = name, int(position)
            weights, count = support(raw), int(count)
            assert key not in rows and count > 0
            assert (
                len(weights) <= 6 if name == "Table3" else len(weights) == TABLES[name]
            )
            assert 1 <= key[1] <= (44 if name == "Table3" else totals[name])
            rows[key] = (weights, count)
    assert tuple(totals) == tuple(TABLES) and sum(totals.values()) == TOTAL_POSITIVE
    assert sum(name == "Table3" for name, _ in rows) == 44
    return totals, rows


def binary_tables(totals):
    """Decode delta-varints of colexicographic ranks, in original row order."""
    data = iter(gzip.decompress((ROOT / "supplier-supports.bin.gz").read_bytes()))
    alphabet = (LIMIT + 1) // 2
    choose = [
        tuple(comb(x, k) for x in range(alphabet))
        for k in range(1, max(TABLES.values()) + 1)
    ]
    for name, size in TABLES.items():
        rank = 0
        ceiling = comb(alphabet, size)
        for position in range(1, totals[name] + 1):
            byte = next(data)
            delta, shift = byte & 127, 7
            while byte >= 128:
                byte = next(data)
                delta += (byte & 127) << shift
                shift += 7
                assert shift <= 42
            assert position == 1 or delta > 0
            rank += delta
            assert rank < ceiling
            remainder, high = rank, alphabet
            weights = [0] * size
            for j in range(size - 1, -1, -1):
                values = choose[j]
                high = bisect_right(values, remainder, j, high) - 1
                weights[j] = 2 * high + 1
                remainder -= values[high]
            assert remainder == 0
            yield (name, position), tuple(weights)
    assert next(data, None) is None


def original_tables(directory, references):
    """Check pinned original inputs and yield their positive supports."""
    for entry in (ROOT / "suppliers.sha256").read_text(encoding="ascii").splitlines():
        digest, relative = entry.split()
        with (directory / relative).open("rb") as f:
            assert hashlib.file_digest(f, "sha256").hexdigest() == digest, relative
    tex = (directory / "chenevier.tex").read_text(encoding="utf-8")
    table = tex.split(r"\label{tab:profiles2773}")[0].rsplit(r"\begin{tabular}", 1)[1]
    entries = re.findall(r"\$\\\{([\d,]+)\\\}\$\s*&\s*(\d+)\s*&", table)
    assert len(entries) == 44
    for pos, (raw, count) in enumerate(entries, 1):
        assert references["Table3", pos] == (support(raw), int(count))
    with tarfile.open(directory / "tables/complete_irr.tar.gz") as archive:
        for name, size in TABLES.items():
            stream = (
                archive.extractfile(name)
                if name.startswith("rapport")
                else (directory / "tables" / name).open("rb")
            )
            with stream:
                for pos, line in enumerate(stream, 1):
                    match = RAW_ROW.fullmatch(line.strip())
                    assert match, (name, pos)
                    parts = (match["short"] or match["long"]).rstrip(b",").split(b",")
                    weights = tuple(
                        int(RAW_WEIGHT.fullmatch(p.strip())[1]) for p in reversed(parts)
                    )
                    count = int(match["count"])
                    assert len(weights) == size and count > 0, (name, pos)
                    assert all(i > 0 and i % 2 for i in weights)
                    assert all(a < b for a, b in zip(weights, weights[1:]))
                    key = name, pos
                    if key in references:
                        assert references[key] == (weights, count), key
                    yield key, weights
