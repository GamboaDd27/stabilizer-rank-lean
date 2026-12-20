# Assumptions and scope

[Overview](README.md) · [Paper, Section 9](paper/main.tex#L359) · [Proof guide](PROOF-PATH.md) · [Statement checks](verification/Statements.lean)

There are two questions to ask of a Lean result. What must the caller supply? Which axioms does Lean use in the proof once those inputs are given? The signatures below answer the first question. [Audit.lean](Audit.lean) addresses the second.

## Which results use which hypotheses?

The table omits ordinary input conditions such as normalization and positivity of the register width. Each link opens a complete theorem signature. All names are relative to `RankTransfer`.

| Result | Stabilizer or circuit inputs | Hardness or overlap input |
| --- | --- | --- |
| [Theorem 1, equivalence](RankTransfer/MainResults.lean#L26) | None | None. `THard` is one side of the equivalence. |
| [Theorem 1, reverse](RankTransfer/Concrete.lean#L24) | None | `AllHard` |
| [Theorem 2, uniform sufficiency](RankTransfer/MainResults.lean#L56) | None | `THard` |
| [Theorem 2, necessity](RankTransfer/VariableWidth.lean#L99) | None | None |
| [Theorem 2, equivalence](RankTransfer/MainResults.lean#L63) | None | `THard` |
| [Proposition 5, finite product](RankTransfer/FiniteTransfer.lean#L88) | Instrument with independent test outcomes on the input | T bound at the specified length |
| [Product without the factor five](RankTransfer/OverlapConsequences.lean#L18) | Same, positive output length | T exponent at all sufficiently large lengths |
| [T and CCZ overlap equivalences](RankTransfer/CatalyticTransfer.lean#L83) | None | None. Both are equivalences with `THard`. |
| [Section 5.1, numerical application](RankTransfer/MainResults.lean#L29) | None | `TFidelity` |
| [Corollary 8, nonidentical qubits](RankTransfer/ProductCorollaries.lean#L41) | None | `THard` |
| [Subexponential rank for vanishing mean gap](RankTransfer/ProductCorollaries.lean#L75) | None | None |
| [Section 7, arbitrary pure qubits](RankTransfer/CCZ/Qubit.lean#L74) | None | None |
| [Section 7, qubit rank bound](RankTransfer/ExactConcentration.lean#L24) | None | `CCZFidelity` |
| [Section 7.1, exact CCZ outputs](RankTransfer/FaceTrials.lean#L16) | None | None |
| [Section 7.1, quantitative rank bound](RankTransfer/FaceTrials.lean#L30) | None | `CCZFidelity` |
| [Section 7.2, catalytic conversion](RankTransfer/Catalysis/Chain.lean#L65) | None | None |
| [Section 7.2, catalytic rate](RankTransfer/CatalyticTransfer.lean#L29) | None | `THard` |
| [Section 7.2, second equivalence proof](RankTransfer/CatalyticTransfer.lean#L79) | None | None |
| [Catalytic face-center bound, factor 1.001396](RankTransfer/OverlapConsequences.lean#L79) | None | `TFidelity` |
| [Proposition 10, parity branch](RankTransfer/Concrete.lean#L19) | None | `TFidelity` |

For Theorem 2, $D$ bounds the number of qubits in each block. [Zero padding](RankTransfer/Padding.lean) preserves approximate rank and the best squared stabilizer overlap. [The fixed-width results](RankTransfer/MainResults.lean#L44) therefore apply to variable widths. Necessity uses positive error, while sufficiency is uniform in $0\leq\delta<1$.

## Proved stabilizer laws

The original theorem signatures and [locked statements](verification/Statements.lean) remain unchanged. Lean supplies all four structural inputs for the concrete [`Ray` predicate](RankTransfer/Qubits.lean#L29). A [recursive two-row normal form](RankTransfer/NormalForm.lean#L122) describes a ray using a single nonzero row or two rows related by a Pauli word. The zero vector is allowed.

| Proof | What Lean checks |
| --- | --- |
| [`Qubits.pauli_laws`](RankTransfer/NormalForm.lean#L25) | Zero membership, flatness, power-of-two support for nonzero rays, prepending, products, bit copying and reversible normalization with a spectator qubit. |
| [`Qubits.slice_blocks`](RankTransfer/Slicing.lean#L141) | Fixing trailing computational outcomes preserves rays. |
| [`Qubits.restriction_blocks`](RankTransfer/Slicing.lean#L124) | Any positions may be kept and reordered. |
| [`Qubits.basis_laws`](RankTransfer/NormalForm.lean#L82) | A nearest stabilizer extends to an orthonormal stabilizer basis. Tensor products of local rays remain rays. |

## Preparation and concentration

- [`Qubits.steane_implementation`](RankTransfer/SteaneCircuit.lean#L64) proves the [finite circuit specification](RankTransfer/Assembly.lean#L21) for every width after a successful X/Z reduction path. For any chosen depth and positive retry count it supplies trace-preserving matrices, a bound on the single-output error, and preservation of stabilizer rays under parallel use. The latter applies even to stabilizers entangled across attempts. Lean [selects a sufficient depth and retry count](RankTransfer/Steane.lean#L120) and derives [Lemma 7](RankTransfer/MainResults.lean#L18) for any positive tolerance.
- [`Concentration.face_trials`](RankTransfer/FaceTrials.lean#L16) proves [`FaceTrials`](RankTransfer/Concentration.lean#L176). The [eight-copy circuit](RankTransfer/CCZ/Trial.lean) has twelve accepted transcripts of probability $2/81$ each before refinement. Each gives the exact CCZ ket up to a scalar. [Repetition](RankTransfer/Distill/Repetition.lean) proves completeness and preservation of rays on arbitrary inputs and the product law on the face input. The face case has total probability $8/27$.
- [`Concentration.qubit_trials`](RankTransfer/CCZ/Qubit.lean#L74) proves the eight-copy success law for every normalized pure qubit. The [positivity criterion](RankTransfer/ExactConcentration.lean#L19) includes stabilizer inputs, on which the success probability is zero. [`block_trials`](RankTransfer/ExactConcentration.lean#L37) extends the construction to eight copies of a pure non-stabilizer block by requiring the same reduction path in each copy.
- [Catalysis](RankTransfer/Catalysis/Chain.lean#L65) borrows one T state. Its [rank cost](RankTransfer/Catalysis/Rank.lean#L37) is at most a factor of two for the entire batch. The [finite overlap inequality](RankTransfer/Catalysis/Overlap.lean#L76) compares the CCZ overlap to T rank at error $1/2$ without any hardness assumption. Under `THard`, [`catalytic_rate_of_exponent`](RankTransfer/CatalyticTransfer.lean#L29) gives an exponential lower bound for repeated inputs. This argument leaves the numerical `CCZFidelity` and `TFidelity` estimates external.
- [`Qubits.face_runs`](RankTransfer/FaceCircuit.lean#L90) constructs a witness for [`Face.Runs`](RankTransfer/Face.lean#L107) on `Concentration.faceKet` for every trial count. Its successful branch has probability $35/648$. The proof covers all measurement outcomes and completeness on arbitrary entangled inputs. [Python](check_face.py) independently checks the accepted branch.

## Hardness and overlap inputs

- [`THard` and `AllHard`](RankTransfer/FromHalf.lean#L18) express eventual exponential growth for $T$ at error $1/2$ and the uniform repeated-input bound respectively. Theorem 1 works with any positive exponent in `THard`.
- [`TFidelity`](RankTransfer/Qubits.lean#L114) bounds squared overlap with powers of $T$ by the rank times the squared norm and a factor $2^{-0.003403k}$. It is used in the numerical application and parity construction.
- [`CCZFidelity`](RankTransfer/Concentration.lean#L163) uses the [general overlap predicate](RankTransfer/Concentration.lean#L20) with the factor $2^{-0.013612j}$. It is used in the separate CCZ estimate.

Either numerical estimate suffices for [fixed-error T hardness](RankTransfer/OverlapConsequences.lean#L44). From `TFidelity`, Lean derives a CCZ exponent of 0.006806 via [tensor powers and catalysis](paper/lean-addendum.md). The separate `CCZFidelity` hypothesis specifies 0.013612.

The paper takes the last two estimates from Labib and Russo, Theorem 1. See [attribution and dependencies](ATTRIBUTION.md). The Lean development does not derive either estimate or the underlying arithmetic tensor geometry results.

## How to review a claim

Run `bash verify.sh` from the repository root. The script checks that the 184 declarations selected in [Audit.lean](Audit.lean) use only `propext`, `Classical.choice` and `Quot.sound`. It also verifies the [SHA-256 digest](verification/statement_lock.sha256) of [Statements.lean](verification/Statements.lean) and asks Lean to type-check its five restatements and two examples. The [additional statement checks](verification/ConcreteStatements.lean) exercise the stronger signatures.

The [verification guide](verification/README.md) describes the checks and the optional comparison across revisions. The [second digest](verification/concrete-v1.sha256) covers the concrete review file and its comparison targets. Both review files share the library's definitions, so changes to those definitions still require review. When intentionally editing a statement, compare the new type with the paper before updating its digest. The audit and statement checks cannot certify the external inputs or their physical interpretation.

Lean derives [Corollary 8](paper/main.tex#L249) from the uniform row estimate and the exact qubit gap. The paper also gives a direct construction using independent coins. That alternative coin construction remains outside this formalization.
