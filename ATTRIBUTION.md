# Attribution and sources

[Overview](README.md) · [Bibliography](paper/main.tex#L374) · [Assumptions](ASSUMPTIONS.md)

**David Fernando Gamboa Salazar** · [ORCID 0009-0002-0052-8764](https://orcid.org/0009-0002-0052-8764)

The [manuscript](paper/main.pdf) and this repository present a fixed-error reduction, an average-infidelity criterion for products and two estimates for the face-center state. The [Lean addendum](paper/lean-addendum.md) combines the T estimate with exact concentration, catalysis and tensor powering to give a third bound. The [citation file](CITATION.cff) identifies the software. The code uses the [Apache License 2.0](LICENSE).

## Mathematical ingredients

| Reference | Role in the argument |
| --- | --- |
| [Aaronson and Gottesman](https://arxiv.org/abs/quant-ph/0406196) and [Dehaene and De Moor](https://arxiv.org/abs/quant-ph/0304125) | Stabilizer measurement rules and normal form. Lean proves the needed laws directly from the Clifford generators via a [recursive row decomposition](RankTransfer/NormalForm.lean#L122). |
| [Reichardt](https://arxiv.org/abs/quant-ph/0411036), Appendix B and Section II | Reduction of pure inputs and Steane distillation. The paper gives a variant using X and Z outcomes. Lean proves the reduction, constructs the [finite circuit](RankTransfer/SteaneCircuit.lean) and derives its [scalar recurrence](RankTransfer/Distill/Step.lean). |
| [Kalra and Sinha](https://arxiv.org/abs/2503.04101) and [Labib and Russo](https://arxiv.org/abs/2612.22763v1) | Clifford averaging for fidelity amplification. The [finite averaging proof](RankTransfer/Averaging.lean#L83) is used at error $1/2$. |
| [Labib and Russo, Theorem 1](https://arxiv.org/abs/2612.22763v1) | The numerical $T$ and CCZ overlap bounds are external inputs. Their argument uses [OpenAI, *Arithmetic tensor geometry*](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Arithmetic-tensor-geometry-December-11-2026/paper.pdf). Theorem 1 of the present manuscript is an equivalence that can be applied to any proof of fixed-error $T$ hardness. |
| [Rizzo and Leone, Theorem 2 and Appendix B.2](https://arxiv.org/abs/2608.13376v2) | The eight-copy concentration protocol and its success formula. The [Lean proof](RankTransfer/CCZ/General.lean) uses complementary pairs and a cyclic Clifford to share the readout across three syndromes. It derives the probability from the branch matrices for all normalized pure qubits. [Section 7.1](paper/main.tex#L309) combines the result with the CCZ overlap estimate. The parity circuit in Section 8 is a separate construction. |
| [Gidney and Fowler](https://arxiv.org/abs/1812.01238) | CCZ-to-$T$ catalysis in [Section 7.2](paper/main.tex#L321). Lean proves a [two-outcome realization](RankTransfer/Catalysis/Gate.lean) and [iterates it](RankTransfer/Catalysis/Chain.lean) with one catalyst. |

## Related rank bounds

The [comparison in Section 1.2](paper/main.tex#L105) discusses [Sinha and Lovitz](https://arxiv.org/abs/2610.06819) on approximate rank, [Liu and Zhou](https://arxiv.org/abs/2612.02236v1) on exact rank, and [Jack Ryan](https://hexagonmath.org/2612.01669v1) on exact and approximate bounds. Other approaches to approximate rank for powers of $T$ include [Liu and Zhou](https://hexagonmath.org/2612.01733v1) and [Lu and Ding](https://hexagonmath.org/2612.01599v1).

## Tools and AI assistance

OpenAI ChatGPT and Codex contributed substantially to developing and revising the mathematical arguments, constructing the eight-copy parity example, searching the literature, writing the manuscript and implementing and testing the Lean and Python code. The manuscript carries the [same disclosure](paper/main.tex#L369).

[Lean 4](https://github.com/leanprover/lean4) and [mathlib](https://github.com/leanprover-community/mathlib4) check the formal statements. [SymPy](https://www.sympy.org/) provides exact arithmetic for the parity calculation. The [assumption table](ASSUMPTIONS.md) specifies what remains outside these checks.

The organization of the proof guide and the paper-to-code table was inspired by [Prince Anand’s Blackadar–Handelman Lean repository](https://github.com/princeanand099/blackadar-handelman-lean4).
