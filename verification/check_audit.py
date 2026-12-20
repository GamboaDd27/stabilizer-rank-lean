"""Validate exactly the declarations requested in Audit.lean (Lean 4.37.0)."""
import json
import re
import sys
from pathlib import Path

expected = set(re.findall(r"^#print axioms ([\w.]+)$", Path("Audit.lean").read_text(), re.M))
text = Path(sys.argv[1]).read_text()
pairs = re.findall(r"'RankTransfer\.([\w.]+)' depends on axioms: \[([^\]]*)\]", text)
seen = {name for name, _ in pairs}
if seen != expected or len(expected) != 184 or len(pairs) != len(expected):
    raise SystemExit(f"Unexpected audit count or targets. Differences: {expected ^ seen}")
allowed = {"propext", "Classical.choice", "Quot.sound"}
for filename in ("comparator.json", "comparator-concrete.json"):
    config = json.loads(Path(__file__).with_name(filename).read_text())
    targets = config["theorem_names"]
    missing = set(targets) - {"RankTransfer." + name for name in seen}
    if missing or not targets or len(targets) != len(set(targets)):
        raise SystemExit(f"Missing, empty or duplicate targets in {filename}: {missing}")
    if set(config["permitted_axioms"]) != allowed:
        raise SystemExit(f"Unexpected axiom policy in {filename}")
for name, axioms in pairs:
    extra = set(a.strip() for a in axioms.split(",")) - allowed
    if extra:
        raise SystemExit(f"Unexpected axioms for {name}: {extra}")
print(f"Standard axioms only for {len(expected)} audited declarations.")
