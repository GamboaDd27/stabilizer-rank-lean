# A fixed-error criterion for exponential approximate stabilizer rank

**David Fernando Gamboa Salazar** · [ORCID 0009-0002-0052-8764](https://orcid.org/0009-0002-0052-8764) · 18 December 2026

[![Verify](https://github.com/GamboaDd27/stabilizer-rank-lean/actions/workflows/verify.yml/badge.svg?branch=main)](https://github.com/GamboaDd27/stabilizer-rank-lean/actions/workflows/verify.yml)
[![Lean 4.37.0](https://img.shields.io/badge/Lean-4.37.0-24557a)](lean-toolchain)
[![mathlib v4.37.0](https://img.shields.io/badge/mathlib-v4.37.0-24557a)](lakefile.toml)

**[Read the paper](paper/main.pdf) · [Lean addendum](paper/lean-addendum.md) · [LaTeX source](paper/main.tex) · [Proof guide](PROOF-PATH.md) · [Assumptions](ASSUMPTIONS.md) · [Verify locally](#verification)**

How many stabilizer states does it take to approximate a product of pure quantum states? For repeated copies of a fixed non-stabilizer state, it suffices to establish exponential growth for powers of $|T\rangle$ at Euclidean error $1/2$. Under the same hypothesis, an average overlap criterion determines when exponential growth persists even if every factor is different.

## Main results

The approximate stabilizer rank $\chi_\delta(x)$ is the fewest stabilizer states whose complex span contains a vector within Euclidean distance $\delta$ of $x$. That vector may be unnormalized.

**Repeated inputs.** Theorem 1 relates two statements. The first says that approximating $k$ copies of $|T\rangle$ at error $1/2$ requires exponentially many stabilizer states. The second says that for every fixed pure non-stabilizer state $\Phi$ on a finite register there is a constant $c_\Phi>0$ such that for all sufficiently large $m$ and all $0\leq\delta<1$,

$$
\chi_\delta(\Phi^{\otimes m}) \geq (1-\delta^2)\cdot 2^{c_\Phi m}.
$$

Lean proves the **equivalence** with no hypotheses. An exponential lower bound for powers of $T$ at error $1/2$ remains an external input when using the forward implication.

**Different inputs.** For each pure block, take one minus its largest squared overlap with a normalized stabilizer state. Under the $T$-state hypothesis, Theorem 2 says that at any fixed $0<\delta<1$, approximate rank grows exponentially in the number of blocks exactly when the average of these gaps stays bounded away from zero. The blocks have bounded size and may be internally entangled. The approximating stabilizers may be entangled across all blocks.

For example, a fixed positive fraction of blocks uniformly separated from stabilizers suffices, even if all other blocks are stabilizers. When the mean gap tends to zero, Lean proves the existence of subexponential approximations at every fixed positive error **without a hardness assumption**.

## Paper and Lean

The formalization covers selected parts of the paper. Each declaration below is in the `RankTransfer` namespace. The links open the corresponding proofs.

| Paper | Lean declaration | Scope |
| --- | --- | --- |
| [Theorem 1](paper/main.tex#L69) · Fixed-error equivalence | [`Qubits.hardness_equivalence`](RankTransfer/MainResults.lean#L26) | No hypotheses |
| [Proposition 5](paper/main.tex#L171) · Independent output errors | [`Qubits.finite_transfer`](RankTransfer/FiniteTransfer.lean#L88) | Product bound at one length, plus its [uniform consequence](RankTransfer/FromHalf.lean#L62) |
| [Lemma 7](paper/main.tex#L211) · Finite preparation | [`Qubits.finite_preparation`](RankTransfer/MainResults.lean#L18) | Any positive error tolerance on a pure non-stabilizer input |
| [Theorem 2](paper/main.tex#L91) · Product criterion | [`Products.variable_criterion_of_hard`](RankTransfer/MainResults.lean#L63) | Bounded widths, assuming only `THard` |
| [Section 6.1](paper/main.tex#L271) · Positive gap implies growth | [`Products.variable_uniform_of_hard`](RankTransfer/MainResults.lean#L56) | Same inputs, uniform in $0\leq\delta<1$ |
| [Section 6.2](paper/main.tex#L278) · Growth implies positive gap | [`Products.variable_necessity`](RankTransfer/VariableWidth.lean#L99) | No hardness, structural or circuit hypothesis |
| [Corollary 8](paper/main.tex#L249) · Nonidentical qubits | [`Products.nonidentical_qubits`](RankTransfer/ProductCorollaries.lean#L41) | One exponent and threshold for all rows at a fixed Bloch separation, assuming `THard` |
| [Vanishing mean gap](paper/main.tex#L103) | [`Products.variable_subexponential`](RankTransfer/ProductCorollaries.lean#L75) | Subexponential rank at each fixed positive error, with no hardness hypothesis |
| [Section 7](paper/main.tex#L291) · Eight identical pure qubits | [`Concentration.qubit_trials`](RankTransfer/CCZ/Qubit.lean#L74) | Exact CCZ with probability $(1-x^6-y^6-z^6)/3$, for every repetition count |
| [Section 7.1](paper/main.tex#L309) · Face-center specialization | [`Concentration.face_trials`](RankTransfer/FaceTrials.lean#L16) | Success probability $8/27$ on eight face-center inputs, with all repetitions proved |
| [Section 7.1](paper/main.tex#L309) · Face-center bound via CCZ | [`Concentration.face_ccz_floor_of_fidelity`](RankTransfer/FaceTrials.lean#L30) | Factor $1.00279$ per eight copies given only `CCZFidelity` |
| [Section 7.2](paper/main.tex#L321) · Catalysis | [`Qubits.Catalysis.chain`](RankTransfer/Catalysis/Chain.lean#L65) | One T state and $j$ CCZ states give $2j+1$ T states on every branch |
| [Section 7.2](paper/main.tex#L321) · Second proof of Theorem 1 | [`Qubits.hardness_equivalence_catalytic`](RankTransfer/CatalyticTransfer.lean#L79) | No hypotheses on the equivalence. The [quantitative bound](RankTransfer/CatalyticTransfer.lean#L29) assumes `THard`. |
| [Proposition 10](paper/main.tex#L327) · Parity construction | [`Qubits.face_bound_concrete`](RankTransfer/Concrete.lean#L19) | Factor $1.000048$ per eight copies of `faceKet` given only `TFidelity` |

### Further consequences in Lean

The [addendum](paper/lean-addendum.md) proves that fixed-error T hardness is equivalent to the existence of exponential squared-overlap decay for [T](RankTransfer/CatalyticTransfer.lean#L93) and separately for [CCZ](RankTransfer/CatalyticTransfer.lean#L83). Tensor powers remove the constant in the catalytic rate. With `TFidelity` alone, [exact concentration followed by catalysis](RankTransfer/OverlapConsequences.lean#L79) gives a face-center factor of **1.001396** per eight copies. The larger factor **1.00279** still uses `CCZFidelity`.

[Section 9](paper/main.tex#L359) describes the earlier snapshot at `5b4bbe5`. The original theorem types and statement lock are preserved. The new results prove the [stabilizer laws](RankTransfer/NormalForm.lean), [arbitrary restrictions](RankTransfer/Slicing.lean), [padding](RankTransfer/Padding.lean), the [complete Steane circuit](RankTransfer/SteaneCircuit.lean), the [parity protocol](RankTransfer/FaceCircuit.lean) and the [eight-copy CCZ protocol](RankTransfer/ExactConcentration.lean) with [catalytic transfer](RankTransfer/CatalyticTransfer.lean). The [assumptions table](ASSUMPTIONS.md) distinguishes the two eight-copy protocols and lists the remaining inputs.

## Verification

With [elan](https://github.com/leanprover/elan), Git, Bash and Python 3 installed, run the following commands. The first build downloads the pinned toolchain, dependencies and mathlib cache.

~~~sh
git clone https://github.com/GamboaDd27/stabilizer-rank-lean.git
cd stabilizer-rank-lean
bash verify.sh
~~~

The script builds with warnings treated as errors, checks [184 declarations](Audit.lean) against Lean's standard axiom list (`propext`, `Classical.choice`, `Quot.sound`) and type-checks [the locked statements](verification/Statements.lean) and [the concrete corollaries](verification/ConcreteStatements.lean). A [second digest](verification/concrete-v1.sha256) covers the concrete statements and their comparison targets. CI also replays the concrete export in a fresh Lean kernel. The [local audit log](verification/audit.log) shows the hypotheses that remain in the theorem types. The Verify badge tracks GitHub Actions on the main branch.

<details>
<summary>Inspect the central theorems in Lean</summary>

~~~lean
import RankTransfer
open RankTransfer

#check Qubits.finite_transfer
#check Qubits.finite_transfer_of_exponent
#check Qubits.steane_implementation
#check Qubits.finite_preparation
#check Qubits.hardness_equivalence
#check Qubits.face_bound_concrete
#check Qubits.face_catalytic_bound
#check Qubits.hardness_iff_t_overlap
#check Qubits.hardness_iff_ccz_overlap
#print Qubits.THard
#print Qubits.AllHard
#check Products.variable_criterion_of_hard
#check Products.variable_necessity
#check Products.nonidentical_qubits
#check Products.variable_subexponential
#check Concentration.qubit_trials
#check Concentration.block_trials
#check Qubits.Catalysis.ccz_from_half
#check Qubits.hardness_equivalence_catalytic
#check Concentration.face_trials
#check Concentration.face_ccz_floor_of_fidelity
#print axioms Products.variable_criterion_of_hard
~~~

For the full list, run `lake env lean Audit.lean` after building the project.

</details>

<details>
<summary>Reproduce the independent parity calculation with Python 3.12</summary>

~~~sh
python3 -m venv .venv
.venv/bin/python -m pip install -r requirements.txt
.venv/bin/python check_face.py
~~~

[The script](check_face.py) constructs the $2\times256$ Kraus matrix for the successful branch of the parity circuit. It checks the exact acceptance probability $35/648$ and the conditional infidelity. See the [recorded output](verification/face.log). Lean constructs [the complete instrument](RankTransfer/FaceCircuit.lean#L90), including the failed branches.

</details>

## Documentation

- [Proof guide](PROOF-PATH.md) follows the argument from all measurement outcomes to the two main theorems.
- [Assumptions](ASSUMPTIONS.md) identifies the inputs required by each result.
- [Verification guide](verification/README.md) explains the statement checks and optional comparison between revisions.
- [Attribution](ATTRIBUTION.md) connects the paper to prior work and describes AI assistance.
- [Release notes](RELEASE.md) describe the changes in v0.3.0.

## Citation

The following entry cites the software. For the mathematical argument, cite the accompanying [manuscript](paper/main.pdf) as well.

~~~bibtex
@software{GamboaSalazar2026StabilizerRank,
  author  = {Gamboa Salazar, David Fernando},
  title   = {A fixed-error criterion for exponential approximate stabilizer rank},
  year    = {2026},
  version = {0.3.0},
  url     = {https://github.com/GamboaDd27/stabilizer-rank-lean}
}
~~~

[Machine-readable citation](CITATION.cff) · [Apache-2.0 code license](LICENSE)

OpenAI ChatGPT and Codex contributed substantially to the mathematical arguments, code, verification and writing. [Details and references](ATTRIBUTION.md).
