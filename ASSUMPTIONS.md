# Assumptions and scope

[Overview](README.md) · [Paper, Section 9](paper/main.tex#L359) · [Proof guide](PROOF-PATH.md) · [Statement checks](verification/Statements.lean)

There are two questions to ask of a Lean result. What must the caller supply? Which axioms does Lean use in the proof once those inputs are given? The signatures below answer the first question. [Audit.lean](Audit.lean) addresses the second.

## Which results use which hypotheses?

The table omits ordinary input conditions such as normalization and positivity of the register width. Each link opens a complete theorem signature. All names are relative to `RankTransfer`.

| Result | Stabilizer or circuit inputs | Hardness or overlap input |
| --- | --- | --- |
| [Theorem 1, equivalence](RankTransfer/Equivalence.lean#L65) | `Pauli.Laws`, `SliceClosed`, `SteaneImplementation` | None. `THard` is one side of the equivalence. |
| [Theorem 1, forward](RankTransfer/FromHalf.lean#L106) | Same three inputs | `THard` |
| [Theorem 1, reverse](RankTransfer/Equivalence.lean#L47) | `Pauli.Laws` | `AllHard` |
| [Theorem 2, sufficiency](RankTransfer/Density.lean#L96) | `Pauli.Laws`, `RestrictionClosed`, `SteaneImplementation` | `THard` |
| [Theorem 2, necessity](RankTransfer/ProductCriterion.lean#L41) | `BasisLaws` | None |
| [Theorem 2, equivalence](RankTransfer/ProductCriterion.lean#L70) | All four inputs from the two preceding rows | `THard` |
| [Section 5.1, numerical application](RankTransfer/Assembly.lean#L51) | `Pauli.Laws`, `SliceClosed`, `SteaneImplementation` | `TFidelity` |
| [Section 7.1, exact CCZ outputs](RankTransfer/Concentration.lean#L182) | `SliceClosed`, `FaceTrials` | `CCZFidelity` |
| [Proposition 10, parity branch](RankTransfer/Assembly.lean#L73) | `SliceClosed`, `Face.Runs` for every trial count | `TFidelity` |

**A useful distinction for Theorem 2.** The manuscript proves necessity from ordinary stabilizer basis facts. The Lean proof receives those facts through `BasisLaws`. It requires neither a lower bound on the rank of a magic state nor a distillation protocol. The sufficiency theorem yields a lower bound uniform in $0\leq\delta<1$. The equivalence uses a fixed $0<\delta<1$ because the upper bound divides by $\delta^2$.

## Structural inputs

The concrete [`Ray` predicate](RankTransfer/Qubits.lean#L29) starts with computational basis vectors and closes under complex scaling, Hadamard, phase, CNOT and Pauli Z masks. In particular the cone contains zero. The project [proves computational basis closure for grouped blocks](RankTransfer/Qubits.lean#L39). The following additional facts enter as parameters.

| Definition | What the caller supplies |
| --- | --- |
| [`Pauli.Laws`](RankTransfer/Pauli.lean#L43) | Zero membership, equal magnitudes on the support, support size a power of two, closure under the specified prepending, product and bit-copying operations, and a reversible normalization map that preserves membership on the trailing register and its extension. |
| [`SliceClosed`](RankTransfer/Grouping.lean#L35) | Fixing any computational outcome on the trailing blocks preserves the cone. This handles unused copies. |
| [`Products.RestrictionClosed`](RankTransfer/Selection.lean#L25) | The analogous property for any chosen positions and reordering. A proof for a heterogeneous row may need to select widely separated blocks. |
| [`Products.BasisLaws`](RankTransfer/Truncation.lean#L98) | Every unit vector admits an orthonormal stabilizer basis whose first vector attains the best overlap. Tensor products of the local rays belong to the grouped cone. |

## Preparation and concentration

- [`Qubits.SteaneImplementation`](RankTransfer/Assembly.lean#L21) specifies finite instruments after a successful X/Z reduction path. For any chosen depth and positive retry count it supplies trace-preserving matrices, a bound on the single-output error, and preservation of stabilizer rays under parallel use. The latter applies even to stabilizers entangled across attempts. Lean [selects a sufficient depth and retry count](RankTransfer/Steane.lean#L120).
- [`Concentration.FaceTrials`](RankTransfer/Concentration.lean#L145) supplies the [branch data](RankTransfer/Concentration.lean#L52) for repeated eight-copy trials on the face-center state. These include completeness, preservation of rays, the product law of the outcomes on the true input and exact CCZ outputs for the successes. Lean evaluates the supplied formula at the face-center coordinates to obtain $8/27$.
- [`Face.Runs`](RankTransfer/Face.lean#L107) describes a different eight-copy protocol. It supplies the branch maps, outcome law and the output in translated $T$ coordinates. Lean checks the scalar calculation. [Python](check_face.py) checks the successful branch by an independent matrix calculation. The full instrument, including failures, still enters through `Runs`.

## Hardness and overlap inputs

- [`THard` and `AllHard`](RankTransfer/FromHalf.lean#L18) express eventual exponential growth for $T$ at error $1/2$ and the uniform repeated-input bound respectively. Theorem 1 works with any positive exponent in `THard`.
- [`TFidelity`](RankTransfer/Qubits.lean#L114) bounds squared overlap with powers of $T$ by the rank times the squared norm and a factor $2^{-0.003403k}$. It is used in the numerical application and parity construction.
- [`CCZFidelity`](RankTransfer/Concentration.lean#L132) uses the [general overlap predicate](RankTransfer/Concentration.lean#L20) with the factor $2^{-0.013612j}$. It is used in the separate CCZ estimate.

The paper takes the last two estimates from Labib and Russo, Theorem 1. See [attribution and dependencies](ATTRIBUTION.md). The Lean development does not derive either estimate or the underlying arithmetic tensor geometry results.

## How to review a claim

Run `bash verify.sh` from the repository root. The script checks that the 52 declarations selected in [Audit.lean](Audit.lean) use only `propext`, `Classical.choice` and `Quot.sound`. It also verifies the [SHA-256 digest](verification/statement_lock.sha256) of [Statements.lean](verification/Statements.lean) and asks Lean to type-check its five restatements and two examples. The two examples check zero gap for a unit stabilizer and exhibit a non-stabilizer subject to `Pauli.Laws`.

The [verification guide](verification/README.md) describes the checks and the optional comparison across revisions. The digest covers the review file. Its statements share the library's definitions, so changes to those definitions still require review. When intentionally editing a statement, compare the new type with the paper before updating its digest. The audit and statement checks cannot certify the external inputs or their physical interpretation.

The [paper](paper/main.tex#L268) handles bounded, varying block widths by padding. The formalized product theorem fixes the width. The alternative qubit argument in [Corollary 8](paper/main.tex#L249) and the [catalytic proof](paper/main.tex#L321) also remain in the manuscript.
