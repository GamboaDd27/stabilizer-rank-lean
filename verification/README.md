# Reviewing the Lean statements

[Project overview](../README.md) · [Hypotheses](../ASSUMPTIONS.md) · [Theorem map](../PROOF-PATH.md)

## Checks on every push

From the repository root, run `bash verify.sh`. The [workflow](../.github/workflows/verify.yml) also runs a separate [Python calculation](../check_face.py).

| Check | What to inspect |
| --- | --- |
| Lean build | [`lakefile.toml`](../lakefile.toml) and [the pinned revisions](../lake-manifest.json). The [recorded build](build.log) used local mirrors of the pinned dependencies. Leave `LEAN_PACKAGE_OVERRIDE` unset for the ordinary Git-based build. |
| Axiom audit | [`Audit.lean`](../Audit.lean) selects 184 declarations and prints types and definitions. [`check_audit.py`](check_audit.py) checks the set of names, count and axiom lists. See the [recorded audit](audit.log). |
| Original statements | [`Statements.lean`](Statements.lean) checks five parameterized theorems and two examples. Its [original digest](statement_lock.sha256) is unchanged. |
| Concrete statements | [`ConcreteStatements.lean`](ConcreteStatements.lean) checks the two main results, Proposition 5, the product corollaries, exact trials, catalysis, the overlap equivalences and the numerical rates. The [v1 digest](concrete-v1.sha256) covers this file and the [25 concrete targets](comparator-concrete.json). |
| Kernel replay | CI exports the 25 targets and their dependencies and asks Lean to replay the export in a fresh kernel. Both comparison lists must be subsets of the axiom audit. |
| Parity calculation | [Recorded output](face.log) for the all-even branch on eight face-center inputs. This calculation uses SymPy independently of Lean. |

Both digests protect review text. Changes to shared definitions still need mathematical review. Keep the original digest for historical comparisons. Review intentional changes to the concrete statements and target list before recording a new version.

To reproduce the CI replay after `bash verify.sh`, use the following commands from the repository root. Allow about 240 MiB for the concrete export.

~~~sh
exports="$(mktemp -d)"
python3 verification/export.py --concrete "$exports/concrete.ndjson" &&
"$(lean --print-prefix)/bin/leanchecker" --from-export "$exports/concrete.ndjson"
~~~

This replay checks one export. Comparing revisions is a separate operation.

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

The [default configuration](comparator.json) selects five original theorem names. To compare two revisions that contain all the new declarations, add `--concrete` to both export commands and use `comparator-concrete.json` for the Comparator configuration. Both inputs come from explicit exports. The challenge name labels the reviewed snapshot. Comparator checks statement agreement and the permitted axioms, then replays the solution export in Lean's kernel. Only a successful exit from the full command counts as a completed Comparator run.

A successful comparison concerns the supplied exports. Record their source revisions and the origin of the trusted reference separately. Comparing revisions preserves the reference's meaning only to the extent that its definitions and theorem statements already express the intended mathematics.
