# A fixed-error criterion for exponential approximate stabilizer rank

**David Fernando Gamboa Salazar** · [ORCID 0009-0002-0052-8764](https://orcid.org/0009-0002-0052-8764) · Lean 4.37.0 · mathlib v4.37.0

How much would it take to prove exponential approximate stabilizer rank for every fixed pure non-stabilizer state? The reduction in this repository shows that it suffices to handle powers of one qubit at a single error.

## Main statement

[RankTransfer.Qubits.hardness_iff](RankTransfer/Equivalence.lean) proves an equivalence under three explicit hypotheses. Both propositions are defined in [FromHalf.lean](RankTransfer/FromHalf.lean).

- **THard** means that some $\gamma>0$ satisfies $\chi_{1/2}(|T\rangle^{\otimes k})\ge 2^{\gamma k}$ for all sufficiently large $k$.
- **AllHard** means that for each fixed pure non-stabilizer state $\Phi$ on a finite positive number of qubits, some $c_\Phi>0$ satisfies the following inequality for all sufficiently large $m$ and all $0\le\delta<1$.

$$
\chi_\delta(\Phi^{\otimes m}) \ge (1-\delta^2)\,2^{c_\Phi m}.
$$

Here $|T\rangle=(|0\rangle+e^{i\pi/4}|1\rangle)/\sqrt{2}$. The error is Euclidean distance to a vector in a span of stabilizer states. The approximating vector can be unnormalized.

The equivalence does not establish either proposition on its own. It uses no tensor-geometry estimate. The key inequality tests all output basis vectors and sums over every classical outcome. For independent outputs with errors $p_i$ in the translated $T$ basis, the resulting penalty is $\prod_i(1+2\sqrt{p_i(1-p_i)})$. A sufficiently small constant error per output preserves an exponential lower bound.

## Fixed-error equivalence and its hypotheses

~~~lean
import RankTransfer
open RankTransfer
#check Qubits.hardness_iff
#print Qubits.THard
#print Qubits.AllHard
~~~

The following hypotheses are arguments to `Qubits.hardness_iff`. Their derivations from primitive gates are outside this Lean development.

| Argument | Required fact | Definition |
| --- | --- | --- |
| `laws` | Stabilizer support sizes, equal magnitudes, closure under elementary constructions and normalization by a Clifford | [Pauli.Laws](RankTransfer/Pauli.lean) |
| `drop` | Fixing computational outcomes on discarded registers preserves stabilizer rays, including zero | [SliceClosed](RankTransfer/Grouping.lean) |
| `realize` | Complete branch maps for finite Steane trees with retries, the specified error bound and stabilizer preservation under parallel use | [SteaneImplementation](RankTransfer/Assembly.lean) |

The numerical theorems `Qubits.all_pure` and `Qubits.all_pure_near_one` additionally take `TFidelity`, an external overlap estimate from [Labib and Russo](https://arxiv.org/abs/2612.22763).

## Products of different pure states

[Products.product_criterion](RankTransfer/ProductCriterion.lean) treats a family of rows of pure states, all with the same fixed positive block width. For a block $x$ let $h(x)$ be one minus the largest squared overlap with a unit stabilizer. Under the T-state hypothesis and the structural and circuit inputs below, for each fixed $0<\delta<1$ the rank grows exponentially exactly when the mean of $h$ is eventually bounded below by a positive constant. Individual blocks can be stabilizer states.

The forward construction uses [selection](RankTransfer/Selection.lean), a [compact cover](RankTransfer/Neighborhoods.lean) and a [counting argument](RankTransfer/Density.lean). It requires `Pauli.Laws`, `SteaneImplementation` and `Products.RestrictionClosed`, the extension of computational slicing to arbitrary choices of retained wires. The converse uses only `Products.BasisLaws` for nearest stabilizer bases and tensor closure. It proves a finite [truncation bound](RankTransfer/Truncation.lean) without any T-state hypothesis. Padding different block widths to a common width is justified in the paper.

## Two eight-copy estimates

[Concentration.face_ccz_floor](RankTransfer/Concentration.lean) proves the factor $1.00279^{\lfloor m/8\rfloor}$ times $1-\delta^2$. It assumes `CCZFidelity` from [Labib and Russo, Theorem 1](https://arxiv.org/abs/2612.22763v1), computational slicing and `FaceTrials` for the instrument of [Rizzo and Leone, Theorem 2](https://arxiv.org/abs/2608.13376v2). Lean verifies the success formula evaluated at the face-center coordinates, the random success count transfer, and the rational floor on the exact base. The concentration circuit itself is an external input.

The separate parity result `Qubits.face_bound` uses `TFidelity`, computational slicing and `Face.Runs`. The Python check covers the parity circuit's successful branch. Both gate-level circuit realizations and the alternative proof via [Gidney and Fowler's catalyst](https://arxiv.org/abs/1812.01238) remain outside Lean. For related exact and small-error bounds see [Jack Ryan, Hexagon 2612.01669v1](https://hexagonmath.org/2612.01669v1).

## Reproduce the checks

Install [elan](https://github.com/leanprover/elan), Git, Bash and Python 3. The first run needs network access for the Lean toolchain, pinned dependencies and mathlib cache. Run from the repository root.

~~~sh
bash verify.sh
~~~

This builds the library with warnings treated as errors, runs [Audit.lean](Audit.lean) and checks 52 declarations against the allowlist `propext`, `Classical.choice` and `Quot.sound`. The audit checks axioms used by the proof terms. Mathematical hypotheses remain visible in theorem types. To inspect them directly after building, run `lake env lean Audit.lean`.

The separate symbolic check uses Python 3.12 and the pinned packages in [requirements.txt](requirements.txt).

~~~sh
python3 -m venv .venv
.venv/bin/python -m pip install -r requirements.txt
.venv/bin/python check_face.py
~~~

It constructs the $2\times256$ Kraus matrix for eight copies of the face-center state and verifies an exact acceptance probability $35/648$ and conditional infidelity $(1-(28\sqrt3+1)/(35\sqrt2))/2$. The final four lines give an independent numerical comparison with the 15-to-1 recurrence.

[Verification logs](verification/) record a local build using mirrors of the pinned sources, the axiom report and the independent calculation. The standard build uses the committed Git manifest. For local mirrors only, `LEAN_PACKAGE_OVERRIDE` may point to a Lake package override with the same revisions. The [GitHub workflow](.github/workflows/verify.yml) runs the Lean and Python checks in separate jobs.

## Additional module guide

| Topic | Modules |
| --- | --- |
| Rank, approximation and transfer through an instrument | [Core](RankTransfer/Core.lean) |
| Independent blocks, probabilities, grouping and rates | [Tensor](RankTransfer/Tensor.lean), [Grouping](RankTransfer/Grouping.lean), [Rate](RankTransfer/Rate.lean), [Universal](RankTransfer/Universal.lean) |
| Stabilizer rays, reduction by single-qubit measurements and preparation | [Qubits](RankTransfer/Qubits.lean), [Pauli](RankTransfer/Pauli.lean), [Steane](RankTransfer/Steane.lean), [Assembly](RankTransfer/Assembly.lean) |
| Clifford averaging, overlap and the two implications | [Averaging](RankTransfer/Averaging.lean), [Reflections](RankTransfer/Reflections.lean), [FromHalf](RankTransfer/FromHalf.lean), [Equivalence](RankTransfer/Equivalence.lean) |
| Variable numbers of successes and the face-center bound | [Flagged](RankTransfer/Flagged.lean), [Face](RankTransfer/Face.lean), [check_face.py](check_face.py) |

## Background and attribution

The argument uses the stabilizer normal form of [Dehaene and De Moor](https://arxiv.org/abs/quant-ph/0304125), [Reichardt's distillation protocol](https://arxiv.org/abs/quant-ph/0411036) and Clifford averaging as developed by [Kalra and Sinha](https://arxiv.org/abs/2503.04101) and [Labib and Russo](https://arxiv.org/abs/2612.22763).

OpenAI ChatGPT and Codex contributed substantially to the mathematical arguments, the eight-copy construction, implementation, literature search, testing and drafting. See [CITATION.cff](CITATION.cff) for authorship and version information. The code is distributed under [Apache-2.0](LICENSE).
