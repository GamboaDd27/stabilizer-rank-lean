# A fixed-error criterion for exponential approximate stabilizer rank

**David Fernando Gamboa Salazar** · [ORCID 0009-0002-0052-8764](https://orcid.org/0009-0002-0052-8764) · 18 December 2026

[![Verify](https://github.com/GamboaDd27/stabilizer-rank-lean/actions/workflows/verify.yml/badge.svg?branch=main)](https://github.com/GamboaDd27/stabilizer-rank-lean/actions/workflows/verify.yml)
[![Lean 4.37.0](https://img.shields.io/badge/Lean-4.37.0-24557a)](lean-toolchain)
[![mathlib v4.37.0](https://img.shields.io/badge/mathlib-v4.37.0-24557a)](lakefile.toml)

**[Read the paper](paper/main.pdf) · [LaTeX source](paper/main.tex) · [Proof guide](PROOF-PATH.md) · [Assumptions](ASSUMPTIONS.md) · [Verify locally](#verification)**

How many stabilizer states does it take to approximate a product of pure quantum states? For repeated copies of a fixed non-stabilizer state, it suffices to establish exponential growth for powers of $|T\rangle$ at Euclidean error $1/2$. Under the same hypothesis, an average overlap criterion determines when exponential growth persists even if every factor is different.

## Main results

The approximate stabilizer rank $\chi_\delta(x)$ is the fewest stabilizer states whose complex span contains a vector within Euclidean distance $\delta$ of $x$. That vector may be unnormalized.

**Repeated inputs.** Theorem 1 relates two statements. The first says that approximating $k$ copies of $|T\rangle$ at error $1/2$ requires exponentially many stabilizer states. The second says that for every fixed pure non-stabilizer state $\Phi$ on a finite register there is a constant $c_\Phi>0$ such that for all sufficiently large $m$ and all $0\leq\delta<1$,

$$
\chi_\delta(\Phi^{\otimes m}) \geq (1-\delta^2)\cdot 2^{c_\Phi m}.
$$

Lean proves the **equivalence** given the structural and circuit hypotheses below. To infer the second statement by this route, one must supply a proof of the first.

**Different inputs.** For each pure block, take one minus its largest squared overlap with a normalized stabilizer state. Under the $T$-state hypothesis, Theorem 2 says that at any fixed $0<\delta<1$, approximate rank grows exponentially in the number of blocks exactly when the average of these gaps stays bounded away from zero. The blocks have bounded size and may be internally entangled. The approximating stabilizers may be entangled across all blocks.

For example, a fixed positive fraction of blocks uniformly separated from stabilizers suffices, even if all other blocks are stabilizers. When the mean gap tends to zero, the paper gives subexponential approximations at every fixed positive error **without a hardness assumption**.

## Paper and Lean

The formalization covers selected parts of the paper. Each declaration below is in the `RankTransfer` namespace. The links open the corresponding proofs.

| Paper | Lean declaration | Scope |
| --- | --- | --- |
| [Theorem 1](paper/main.tex#L69) · Fixed-error equivalence | [`Qubits.hardness_iff`](RankTransfer/Equivalence.lean#L65) | Stabilizer laws, slicing and Steane implementation |
| [Theorem 2](paper/main.tex#L91) · Product criterion | [`Products.product_criterion`](RankTransfer/ProductCriterion.lean#L70) | Fixed block width, both directions |
| [Section 6.1](paper/main.tex#L271) · Positive gap implies growth | [`Products.positive_to_uniform`](RankTransfer/Density.lean#L96) | Uses $T$ hardness and the preparation hypotheses |
| [Section 6.2](paper/main.tex#L278) · Growth implies positive gap | [`Products.exponential_to_gap`](RankTransfer/ProductCriterion.lean#L41) | Uses the basis laws alone |
| [Section 7.1](paper/main.tex#L309) · Face-center bound via CCZ | [`Concentration.face_ccz_floor`](RankTransfer/Concentration.lean#L182) | Factor $1.00279$ per eight copies under the CCZ inputs |
| [Proposition 10](paper/main.tex#L327) · Parity construction | [`Qubits.face_bound`](RankTransfer/Assembly.lean#L73) | Factor $1.000048$ per eight copies under the $T$ overlap and circuit inputs |

[Section 9](paper/main.tex#L359) describes the formalization boundary. The paper gives the padding argument for varying block widths, the alternative qubit equalization argument and the catalytic proof. The gate-level derivations and external overlap estimates remain outside Lean.

## Verification

With [elan](https://github.com/leanprover/elan), Git, Bash and Python 3 installed, run the following commands. The first build downloads the pinned toolchain, dependencies and mathlib cache.

~~~sh
git clone https://github.com/GamboaDd27/stabilizer-rank-lean.git
cd stabilizer-rank-lean
bash verify.sh
~~~

The script builds with warnings treated as errors, checks [52 declarations](Audit.lean) against Lean's standard axiom list (`propext`, `Classical.choice`, `Quot.sound`) and type-checks [five restated results and two examples](verification/Statements.lean). The [local audit log](verification/audit.log) shows the hypotheses that remain in the theorem types. The Verify badge tracks GitHub Actions on the main branch.

<details>
<summary>Inspect the central theorems in Lean</summary>

~~~lean
import RankTransfer
open RankTransfer

#check Qubits.hardness_iff
#print Qubits.THard
#print Qubits.AllHard
#check Products.product_criterion
#check Products.exponential_to_gap
#print axioms Products.product_criterion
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

[The script](check_face.py) constructs the $2\times256$ Kraus matrix for the successful branch of the parity circuit. It checks the exact acceptance probability $35/648$ and the conditional infidelity. See the [recorded output](verification/face.log). The complete instrument remains a hypothesis of the Lean theorem.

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
