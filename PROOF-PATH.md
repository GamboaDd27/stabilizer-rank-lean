# How the proof works

[Overview](README.md) · [Manuscript](paper/main.pdf) · [Inputs to each theorem](ASSUMPTIONS.md)

The two main results share a transfer argument. To see why it is useful, imagine preparing $k$ independent qubits, each with a small fixed error $p>0$. The probability of seeing no errors is $(1-p)^k$. A proof that only looks at that outcome eventually loses almost all the probability. [Lemma 3](paper/main.tex#L119) sums over every outcome and every vector in a test basis. This makes a fixed number of input copies per output sufficient.

## 1. Transfer an approximation

| Paper | Where to look | What happens there |
| --- | --- | --- |
| Section 1 | [`RankLE` and `Approx`](RankTransfer/Core.lean#L29), [`chi`](RankTransfer/Universal.lean#L18) | A vector belongs to a span of at most $r$ rays. The approximating vector may be unnormalized. |
| Section 2 | [`Instrument`](RankTransfer/Core.lean#L59), [`RankLE.map`](RankTransfer/Core.lean#L35) | Each branch preserves rays. Completeness preserves the sum of squared norms over branches. |
| Lemma 3 | [`Instrument.whole`](RankTransfer/Core.lean#L129) | Bound the effect of approximation error simultaneously across the entire output basis. |
| Equation (6) | [`parallel_tp`](RankTransfer/Tensor.lean#L98), [`root_factor`](RankTransfer/Tensor.lean#L140) | On a product input the probability term factors over independent preparations. |
| Lemma 4 | [`Averaging.half_to_overlap`](RankTransfer/Averaging.lean#L83), [`Qubits.overlap_from_half`](RankTransfer/Reflections.lean#L170) | Average Clifford translates to convert a bound at one error into a bound on individual coordinates. |
| Proposition 5 | [`Qubits.finite_transfer`](RankTransfer/FiniteTransfer.lean#L88), [`finite_transfer_uniform`](RankTransfer/FromHalf.lean#L62) | Equation (8) keeps each error probability. [Parallel preparations](RankTransfer/FiniteTransfer.lean#L98) give the law used in [`blocks_from_half`](RankTransfer/FromHalf.lean#L75). |

For output-basis probabilities $P(a)$, rank budget $r$ and squared overlap bound $rq$ on unit vectors of rank at most $r$, Lemma 3 gives

$$
1-\delta^2 \leq rq\left(\sum_a \sqrt{P(a)}\right)^2.
$$

If the true outputs are independent, the last factor becomes $\prod_i(1+2\sqrt{p_i(1-p_i)})$. This is a mathematical test in a basis. The circuit does not need to measure in that basis. The [identity](RankTransfer/FiniteTransfer.lean#L17) needs independence only of the test outcomes on the true input. The proof allows an arbitrary global approximant.

## 2. Repeated inputs · Theorem 1

**Forward implication.** Suppose $T$ has an exponential lower bound with exponent $g>0$ at Euclidean error $1/2$.

1. [`Pauli.reduce`](RankTransfer/Pauli.lean#L180) uses the stabilizer laws to find a sequence of single-qubit X or Z outcomes leaving a nonzero non-stabilizer qubit. This is Lemma 6.
2. [`Steane.uniform_gap`](RankTransfer/Steane.lean#L16) and [`Steane.finite_with_leaves`](RankTransfer/Steane.lean#L120) give a finite depth and retry count for a chosen positive error tolerance. [`Qubits.steane_implementation`](RankTransfer/SteaneCircuit.lean#L64) constructs the matrices and proves the [specification](RankTransfer/Assembly.lean#L21). [Lemma 7](RankTransfer/MainResults.lean#L18) combines these facts.
3. [`Approx.discard`](RankTransfer/Grouping.lean#L56) handles leftover copies. [`Qubits.all_of_half`](RankTransfer/FromHalf.lean#L98) groups the other copies into equal blocks and applies the finite transfer estimate. The tolerated single-output error is $(2^{g/4}-1)^2$.

**Reverse implication.** [`Qubits.half_of_all`](RankTransfer/Equivalence.lean#L47) specializes the all-state bound to the unit $T$ state and error $1/2$, then absorbs the constant factor into a smaller exponent. [`Qubits.hardness_equivalence`](RankTransfer/MainResults.lean#L26) joins both directions with the structural and circuit proofs supplied.

## 3. Products of different inputs · Theorem 2

For row $m$, each of the $m$ factors can be different. The fixed-width proof uses a common positive width $d$. The [gap](RankTransfer/Neighborhoods.lean#L19) of each factor is one minus the supremum of its squared overlap with a normalized stabilizer. [`PositiveGap`](RankTransfer/Density.lean#L18) asks for the sum of these gaps to be at least $am$ eventually for some $a>0$.

### Sufficiency

One preparation that works with a strict margin on a fixed state also works on sufficiently close, possibly distinct inputs. [Continuity](RankTransfer/Neighborhoods.lean#L80) and a [finite cover](RankTransfer/Neighborhoods.lean#L106) give finitely many such preparations on states with gap at least $a/2$. A [counting argument](RankTransfer/Density.lean#L60) finds a single preparation that can be used on linearly many disjoint groups. [Selection](RankTransfer/Selection.lean#L49) and [packing](RankTransfer/Selection.lean#L78) handle nonconsecutive inputs. [`uniform_for_gap`](RankTransfer/Density.lean#L98) chooses the exponent and threshold before the row. [`positive_to_uniform`](RankTransfer/Density.lean#L147) then applies the estimate to an eventual lower bound on the mean gap.

For **Corollary 8**, [`qubit_gap`](RankTransfer/QubitGap.lean#L116) computes the exact gap as half of one minus the largest absolute Bloch coordinate. Each qubit in the hypothesis contributes at least $\varepsilon/2$. [`nonidentical_qubits`](RankTransfer/ProductCorollaries.lean#L41) applies the row estimate and removes singleton block indices. Its constants work for every permitted product and every error below one.

### Necessity

Choose a local stabilizer basis containing a nearest stabilizer in each block. [`truncate`](RankTransfer/Truncation.lean#L20) keeps the large coordinates of the product and controls the squared norm discarded. For any $t>0$ and $\delta>0$, [`product_upper`](RankTransfer/ProductCriterion.lean#L20) gives the finite estimate

$$
\delta^2\chi_\delta(X_m)\leq \exp\left(mt+\frac{2^d}{t}\sum_{i=1}^{m}h(\psi_{m,i})\right).
$$

Choose $t=c\log(2)/4$ for a given $c>0$. [`gap_at_scale`](RankTransfer/ProductCriterion.lean#L42) shows that any sufficiently long row of rank at least $2^{cm}$ has mean gap at least $t^2/2^d$. This gives [necessity](RankTransfer/ProductCriterion.lean#L67). If the mean tends to zero, every sufficiently long row falls below that rank for each positive $c$. This proves [subexponential growth](RankTransfer/ProductCorollaries.lean#L64), including for [bounded variable widths](RankTransfer/ProductCorollaries.lean#L75), without a hardness hypothesis. [`product_criterion`](RankTransfer/ProductCriterion.lean#L80) combines the directions at fixed $0<\delta<1$.

## 4. Quantitative examples

These applications use separate overlap estimates. The main equivalence does not depend on their numerical values.

| Application | Formal route |
| --- | --- |
| Section 5.1, repeated inputs | [`independent_blocks`](RankTransfer/Rate.lean#L103) and [`finite_chi`](RankTransfer/Universal.lean#L67) use error at most $10^{-8}$ per preparation. [`near_one_of_fidelity`](RankTransfer/MainResults.lean#L32) handles the near-one error window. |
| Lemma 9 and Section 7.1, exact CCZ successes | [`Flagged.moment`](RankTransfer/Flagged.lean#L67) sums over the success count. [`Concentration.rank_bound`](RankTransfer/Concentration.lean#L131) gives the transfer factor. [`face_trials`](RankTransfer/FaceTrials.lean#L16) supplies the circuit and [`face_ccz_floor_of_fidelity`](RankTransfer/FaceTrials.lean#L30) gives the rational lower bound. |
| Section 7.2, catalysis | [`ccz_from_half`](RankTransfer/Catalysis/Overlap.lean#L76) converts an arbitrary T rank at error $1/2$ to a finite CCZ overlap estimate. [`all_of_half_catalytic`](RankTransfer/CatalyticTransfer.lean#L73) applies this to `THard`. |
| Proposition 10, approximate $T$ outputs | [`Face.output_eq`](RankTransfer/Face.lean#L48) and [`Face.error_bound`](RankTransfer/Face.lean#L56) check the scalar recursion. [`Flagged.transfer`](RankTransfer/Flagged.lean#L86) and [`Qubits.face_bound`](RankTransfer/Assembly.lean#L83) transfer the estimate. [`check_face.py`](check_face.py) checks the successful branch independently. |

The [assumption table](ASSUMPTIONS.md) gives the precise input for each application. The two eight-copy protocols have different success probabilities and different target states.

## 5. Concrete proofs

**Clifford structure.** [Pauli conjugation](RankTransfer/PauliOrbit.lean) pulls a relative Pauli word through the preparation of one row. A Hadamard mixes the rows. The [two-point calculation](RankTransfer/TwoPoint.lean) handles the basis case, and [LinkedRows](RankTransfer/LinkedRows.lean) transports it back. This proves [closure under slicing](RankTransfer/Slicing.lean), including zero outcomes. The [finite amplitude patterns](RankTransfer/RaySupport.lean) make the set of possible squared overlaps finite. A [reversible preparation](RankTransfer/CliffordBasis.lean) extends the maximizing ray to a basis. [Disjoint register products](RankTransfer/RegisterProduct.lean) supply tensor closure.

**Steane preparation.** The success flag selects terms in an unnormalized density matrix. Completeness always sums over every transcript.

1. [PathSum](RankTransfer/Distill/PathSum.lean) proves that diagonal phases and equality constraints preserve rays even on shared wires. Summing over a hidden bit uses a fresh uniform qubit, a Hadamard and a zero outcome. [Trial](RankTransfer/Distill/Trial.lean) uses these facts to compose branch matrices and proves the tensor rule for successful outputs.
2. [Measurement](RankTransfer/Distill/Measurement.lean) realizes each X/Z path with all measurement outcomes. [Orientation](RankTransfer/Distill/Orientation.lean) places the two largest Bloch magnitudes along positive X and Z. [Leaf](RankTransfer/Distill/Leaf.lean) averages the identity and Hadamard branches, keeping their total probability $p$.
3. [Code](RankTransfer/Distill/Code.lean) labels the 128 basis words by a logical bit, a simplex word index and a three-bit offset. A Walsh transform on the index gives three further syndrome bits. The zero syndrome accepts. [Step](RankTransfer/Distill/Step.lean) sums over the 64 pairs of simplex words to derive $D(u)/64$ and $u(N(u)/D(u))^2$, then proves the depth-$n$ formula.
4. [Retry](RankTransfer/Distill/Retry.lean) keeps the first success and measures each discarded qubit. If an attempt succeeds with probability $q$, the total successful weight is $1-(1-q)^r$. [Readout](RankTransfer/Distill/Readout.lean) rotates the successful output, resets to $|0\rangle$ on total failure and expresses the result in the translated $T$ basis. [SteaneCircuit](RankTransfer/SteaneCircuit.lean) proves parallel preservation for globally entangled stabilizers.

**Exact CCZ concentration.** [Syndrome](RankTransfer/CCZ/Syndrome.lean) labels the complementary pairs of eight-bit words by parity and two three-bit registers. [Cycle](RankTransfer/CCZ/Cycle.lean) proves completeness of the four joint syndrome branches. [Symmetry](RankTransfer/CCZ/Symmetry.lean) reduces the three accepted cases to a common projection on the face input.

[Readout](RankTransfer/CCZ/Readout.lean) measures one triple in the X basis and corrects the other. The four odd outcomes cancel the constant part of the [amplitudes](RankTransfer/CCZ/Profile.lean). [Output](RankTransfer/CCZ/Output.lean) identifies the exact CCZ ket and [Trial](RankTransfer/CCZ/Trial.lean) sums the twelve accepted probabilities to $8/27$. [Reset](RankTransfer/Distill/Reset.lean) records failed outputs and resets their registers. [Survivors](RankTransfer/Distill/Survivors.lean) removes these known zeros without losing norm. [Repetition](RankTransfer/Distill/Repetition.lean) constructs the variable-width branch maps for every number of attempts.

**Arbitrary pure qubits.** [General](RankTransfer/CCZ/General.lean) evaluates the three rotated inputs separately. For a unit qubit with Bloch coordinates $(x,y,z)$ the sum of the accepted branch masses is
$$
(1-x^2)(1-y^2)(1-z^2)=(1-x^6-y^6-z^6)/3.
$$
The last equality uses $x^2+y^2+z^2=1$. [Qubit](RankTransfer/CCZ/Qubit.lean) relates positivity to the stabilizer gap. [Reduction](RankTransfer/CCZ/Reduction.lean) chooses a nonzero X/Z reduction path on a general pure non-stabilizer input. If the path has probability $p_{\mathrm{red}}$ and leaves normalized qubit $v$, the probability of an exact CCZ output on eight blocks is $p_{\mathrm{red}}^8$ times the qubit formula at $v$.

**Catalytic proof of Theorem 1.**

1. [Gate](RankTransfer/Catalysis/Gate.lean) implements the Clifford gates and parity measurement on one T and one CCZ state. [Action](RankTransfer/Catalysis/Action.lean) computes both outcome vectors. Each is a scalar multiple of three T states.
2. [Wiring](RankTransfer/Catalysis/Wiring.lean) sets two outputs aside and passes the third to the next step. [Chain](RankTransfer/Catalysis/Chain.lean) gives $2j+1$ T outputs for $j$ successes, including the untouched catalyst for $j=0$.
3. [Rank](RankTransfer/Catalysis/Rank.lean) expands the one borrowed state in its two computational coordinates. Each branch therefore takes rank $r$ to rank at most $2r$. [Overlap](RankTransfer/Catalysis/Overlap.lean) uses completeness and Cauchy–Schwarz to sum the squared amplitudes. The resulting bound multiplies the squared CCZ overlap by the T rank at error $1/2$ on $2j+1$ qubits and bounds that product by $10r$ times the squared norm.
4. [Tensor powers](RankTransfer/TensorPower.lean#L88) remove the fixed constant first from the T overlap estimate and then from [catalysis](RankTransfer/Catalysis/Fidelity.lean#L59). For an eventual T exponent $g$, the CCZ factor is $q=2^{-2g}$ at every positive length. [Exact transfer](RankTransfer/CatalyticTransfer.lean#L29) gives the base $(1-p(1-q))^{-1}$ per eight inputs with no extra prefactor. See the [addendum](paper/lean-addendum.md) for the calculation and the improved face-center rate.

**Parity circuit.** [ParityTree](RankTransfer/ParityTree.lean) uses seven CNOT parity checks on disjoint inputs. [ParityState](RankTransfer/ParityState.lean) proves that the accepted amplitudes have the Bloch coordinates of `Face.output`. [ParityTrial](RankTransfer/ParityTrial.lean) measures the last wire on rejection. [ParityBatch](RankTransfer/ParityBatch.lean) collects successes for any number of attempts, retaining the output coefficient for each transcript. [FaceCircuit](RankTransfer/FaceCircuit.lean) converts output coordinates to the translated $T$ basis and constructs `Face.Runs`.

**Variable widths.** [Padding](RankTransfer/Padding.lean) embeds a register by adding zero ancillas. Projection back to that outcome preserves rays and cannot increase error. The two maps prove exact rank equality. A projected stabilizer has norm at most one, so normalization also gives equality of best overlaps. [VariableWidth](RankTransfer/VariableWidth.lean) collects the ancillas across a row, applies the fixed-width criterion, and states the result on the sum of the original widths.
