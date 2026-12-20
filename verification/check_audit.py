"""Validate exactly the declarations requested in Audit.lean (Lean 4.37.0)."""
import re
import sys
from pathlib import Path

expected = set(re.findall(r"^#print axioms ([\w.]+)$", Path("Audit.lean").read_text(), re.M))
text = Path(sys.argv[1]).read_text()
pairs = re.findall(r"'RankTransfer\.([\w.]+)' depends on axioms: \[([^\]]*)\]", text)
seen = {name for name, _ in pairs}
if seen != expected or len(expected) != 160 or len(pairs) != len(expected):
    raise SystemExit(f"Unexpected audit count or targets. Differences: {expected ^ seen}")
for name, axioms in pairs:
    extra = set(a.strip() for a in axioms.split(",")) - {"propext", "Classical.choice", "Quot.sound"}
    if extra:
        raise SystemExit(f"Unexpected axioms for {name}: {extra}")
print(f"Standard axioms only for {len(expected)} audited declarations.")
