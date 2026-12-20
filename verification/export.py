"""Export the original or concrete results from the current trusted Lean 4.37 checkout."""

import argparse
import json
import os
from pathlib import Path
import subprocess

# Lean 4.37's Lake.Check.compareIt includes these targets alongside the theorems.
# Include them explicitly because the export is produced outside Comparator.
QUOTIENT = "Quot Quot.mk Quot.lift Quot.ind".split()
PRIMITIVES = """
Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble Nat.land
Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight String.ofList Char.ofNat List
eagerReduce Nat String String.mk Char optParam autoParam semiOutParam outParam
""".split()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--concrete", action="store_true", help="Export the concrete targets")
    parser.add_argument("output", type=Path, help="New .ndjson file")
    args = parser.parse_args()
    if Path("lean-toolchain").read_text().strip() != "leanprover/lean4:v4.37.0":
        raise SystemExit("Run from the root of a Lean 4.37.0 checkout.")
    name = "comparator-concrete.json" if args.concrete else "comparator.json"
    config = json.loads(Path(__file__).with_name(name).read_text())
    lake = ["lake"]
    if override := os.getenv("LEAN_PACKAGE_OVERRIDE"):
        lake.append("--packages=" + override)
    # Build this checkout, even if an older .olean exists.
    subprocess.run([*lake, "--no-ansi", "--wfail", "build"], check=True)
    command = [*lake, "env", "leanexport", config["solution_module"], "--",
               *QUOTIENT, *config["theorem_names"], *config["permitted_axioms"],
               *PRIMITIVES]
    output = args.output
    with output.open("xb") as stream:
        try:
            subprocess.run(command, stdout=stream, check=True)
        except BaseException:
            output.unlink()
            raise
    print(f"Exported {len(config['theorem_names'])} declarations to {output}")


if __name__ == "__main__":
    main()
