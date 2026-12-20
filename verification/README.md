# Reviewing the Lean statements

[Project overview](../README.md) · [Hypotheses](../ASSUMPTIONS.md) · [Theorem map](../PROOF-PATH.md)

## Checks on every push

From the repository root, run `bash verify.sh`. The [workflow](../.github/workflows/verify.yml) also runs a separate [Python calculation](../check_face.py).

| Check | What to inspect |
| --- | --- |
| Lean build | [`lakefile.toml`](../lakefile.toml) and [the pinned revisions](../lake-manifest.json). The [recorded build](build.log) used local mirrors of the pinned dependencies. Leave `LEAN_PACKAGE_OVERRIDE` unset for the ordinary Git-based build. |
| Axiom audit | [`Audit.lean`](../Audit.lean) selects 160 declarations and prints types and definitions. [`check_audit.py`](check_audit.py) checks the set of names, count and axiom lists. See the [recorded audit](audit.log). |
| Statement review | [`Statements.lean`](Statements.lean) restates the main equivalence, product criterion, necessity and two quantitative bounds. Lean checks each proof term against the displayed type. Two examples exercise the definitions. [`ConcreteStatements.lean`](ConcreteStatements.lean) separately checks finite preparation for every positive tolerance, the unconditional equivalence, and both product criteria under `THard`. It also checks the uniform constants in Corollary 8, the subexponential bound for both versions of the register, and exact CCZ trials with probability $8/27$. It expands the arbitrary-qubit probability, checks the one-catalyst output for every success count, and checks both the finite overlap inequality and the catalytic rate. The numerical face-center CCZ bound uses only `CCZFidelity`. [The digest](statement_lock.sha256) covers `Statements.lean` alone. |
| Parity calculation | [Recorded output](face.log) for the all-even branch on eight face-center inputs. This calculation uses SymPy independently of Lean. |

The digest covers one file. It gives reviewers a specific statement change to examine if the formalization evolves. A change in a shared definition may require review even if the digest stays the same. For intentional edits, verify the mathematical changes before regenerating the digest with `shasum -a 256 verification/Statements.lean > verification/statement_lock.sha256` from the project root.

## Optional comparison between two revisions

Use this when reviewing a later revision against a **separately reviewed checkout** of the project. The reference and candidate must use the pinned Lean 4.37.0 toolchain. Use trusted source trees and dependencies, as the export script invokes Lake in each checkout. For untrusted submissions, build exports in an appropriately isolated environment first.

The example assumes you are in the repository root and have a separate reference checkout at `../reviewed`. The script can export the original v0.3.0 checkout even if that checkout predates this guide. It builds the current directory and uses the target list next to the script. Use new output filenames outside the repository. Allow about 210 MiB per export, plus the build directories.

~~~sh
reviewer="$PWD/verification"
exports="$(mktemp -d)"
(cd ../reviewed && python3 "$reviewer/export.py" "$exports/reference.ndjson") &&
python3 "$reviewer/export.py" "$exports/candidate.ndjson" &&
lake comparator --config "$reviewer/comparator.json" \
  --challenge-from-export "$exports/reference.ndjson" \
  --solution-from-export "$exports/candidate.ndjson"
~~~

The last command requires Linux with working Bubblewrap isolation. The ordinary project build and statement checks do not require it. See `lake help comparator` for platform requirements and trust assumptions.

The [configuration](comparator.json) selects five theorem names. Both inputs come from explicit exports. The challenge name labels the reviewed snapshot. Comparator checks statement agreement and the permitted axioms, then replays the solution export in Lean's kernel. Only a successful exit from the full command counts as a completed Comparator run.

A successful comparison concerns the supplied exports. Record their source revisions and the origin of the trusted reference separately. Comparing revisions preserves the reference's meaning only to the extent that its definitions and theorem statements already express the intended mathematics.
