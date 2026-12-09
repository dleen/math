"""Extract the five classification tables, their scope and the inference rules.

Each record retains its diagram, including every label, alternative, range,
circle, star and exceptional embedding. TeX line numbers refer to the input.
"""
import argparse
import json
import re
from pathlib import Path

HERE = Path(__file__).resolve().parent
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("source", type=Path, help="classif_xxx2.tex from the KVS arXiv source")
parser.add_argument("--check", action="store_true", help="compare with the bundled catalog")
args = parser.parse_args()
raw = args.source.read_text(encoding="utf-8").splitlines(keepends=True)
# Preserve line numbers while discarding commented-out rows and diagram nodes.
lines = [re.sub(r"(?<!\\)%.*", "", line) for line in raw]
tex = "".join(lines)

def record(name, match):
    start = tex.count("\n", 0, match.start()) + 1
    return dict(name=name, first_line=start, last_line=start + match[0].count("\n"),
                tex=match[0].strip())

catalog = {}
for num, label in enumerate(("sphermod", "newtab2", "rules", "KraemerTab", "BrionTab"), 1):
    match = next(m for m in re.finditer(r"\\begin\{table\}.*?\\end\{table\}", tex, re.S)
                 if "\\label{" + label + "}" in m[0])
    table = record(label, match)
    if num in (1, 2):
        pat = r"\\begin\{texdraw\}.*?\\end\{texdraw\}"
    elif num == 4:
        pat = r"^\\(?:sl|sp|so|ss[A-Z])[^\n]*?(?:\n[ \t]+[^\n]*?)*?&[^\n]*?\\cr[ \t]*$"
    elif num == 5:
        pat = r"\\bdiadraw.*?\\ediadraw.*?&[^&]+&[^&]*?\\cr"
    else:
        pat = None
    if pat:
        table["rows"] = []
        for m in re.finditer(pat, match[0], re.M | (re.S if num != 4 else 0)):
            row = record(len(table["rows"])+1, m)
            row["first_line"] = table["first_line"] + match[0].count("\n", 0, m.start())
            row["last_line"] = row["first_line"] + m[0].count("\n")
            table["rows"].append(row)
    catalog[str(num)] = table

catalog["theorem_and_rule_explanations"] = "".join(raw[833:957])
catalog["classification_input"] = "arXiv:math/0505102v2 (classif_xxx2.tex)"
coverage = {str(k):len(v["rows"]) for k,v in catalog.items() if isinstance(v,dict) and "rows" in v}
assert coverage == {"1":19, "2":16, "4":27, "5":8}, coverage
output = HERE / "kvs_tables.json"
contents = json.dumps(catalog, indent=2) + "\n"
if args.check:
    if output.read_text(encoding="utf-8") != contents:
        parser.error("bundled catalog differs from extraction")
else:
    output.write_text(contents, encoding="utf-8")
print(coverage)
