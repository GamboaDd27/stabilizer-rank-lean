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
| Proposition 5 | [`Qubits.blocks_from_half`](RankTransfer/FromHalf.lean#L48) | Combine these facts at the sufficient error threshold for a positive exponent. |

For output-basis probabilities $P(a)$, rank budget $r$ and squared overlap bound $rq$ on unit vectors of rank at most $r$, Lemma 3 gives

$$
1-\delta^2 \leq rq\left(\sum_a \sqrt{P(a)}\right)^2.
$$

If the true outputs are independent, the last factor becomes $\prod_i(1+2\sqrt{p_i(1-p_i)})$. This is a mathematical test in a basis. The circuit does not need to measure in that basis. Independence is imposed on the true input and the preparation attempts. The proof allows an arbitrary global approximant.

## 2. Repeated inputs · Theorem 1

**Forward implication.** Suppose $T$ has an exponential lower bound with exponent $g>0$ at Euclidean error $1/2$.

1. [`Pauli.reduce`](RankTransfer/Pauli.lean#L180) uses the stabilizer laws to find a sequence of single-qubit X or Z outcomes leaving a nonzero non-stabilizer qubit. This is Lemma 6.
2. [`Steane.uniform_gap`](RankTransfer/Steane.lean#L16) and [`Steane.finite_with_leaves`](RankTransfer/Steane.lean#L120) give a finite depth and retry count for a chosen positive error tolerance. The [circuit hypothesis](RankTransfer/Assembly.lean#L21) supplies maps with the specified properties. Together these implement the part of Lemma 7 needed here.
3. [`Approx.discard`](RankTransfer/Grouping.lean#L56) handles leftover copies. [`Qubits.all_of_half`](RankTransfer/FromHalf.lean#L106) groups the other copies into equal blocks and applies the finite transfer estimate. The tolerated single-output error is $(2^{g/4}-1)^2$.

**Reverse implication.** [`Qubits.half_of_all`](RankTransfer/Equivalence.lean#L47) specializes the all-state bound to the unit $T$ state and error $1/2$, then absorbs the constant factor into a smaller exponent. [`Qubits.hardness_iff`](RankTransfer/Equivalence.lean#L65) joins both directions.

## 3. Products of different inputs · Theorem 2

For row $m$, each of the $m$ factors can be different. The fixed-width proof uses a common positive width $d$. The [gap](RankTransfer/Neighborhoods.lean#L19) of each factor is one minus the supremum of its squared overlap with a normalized stabilizer. [`PositiveGap`](RankTransfer/Density.lean#L18) asks for the sum of these gaps to be at least $am$ eventually for some $a>0$.

### Sufficiency

One preparation that works with a strict margin on a fixed state also works on sufficiently close, possibly distinct inputs. [Continuity](RankTransfer/Neighborhoods.lean#L80) and a [finite cover](RankTransfer/Neighborhoods.lean#L117) give finitely many such preparations on states with gap at least $a/2$. A [counting argument](RankTransfer/Density.lean#L60) finds a single preparation that can be used on linearly many disjoint groups. [Selection](RankTransfer/Selection.lean#L49) and [packing](RankTransfer/Selection.lean#L78) handle nonconsecutive inputs. [`positive_to_uniform`](RankTransfer/Density.lean#L96) applies the same transfer bound as Theorem 1.

### Necessity

Choose a local stabilizer basis containing a nearest stabilizer in each block. [`truncate`](RankTransfer/Truncation.lean#L20) keeps the large coordinates of the product and controls the squared norm discarded. For any $t>0$ and $\delta>0$, [`product_upper`](RankTransfer/ProductCriterion.lean#L20) gives the finite estimate

$$
\delta^2\chi_\delta(X_m)\leq \exp\left(mt+\frac{2^d}{t}\sum_{i=1}^{m}h(\psi_{m,i})\right).
$$

If rank is at least $2^{cm}$ eventually, choose $t=c\log(2)/4$. [`exponential_to_gap`](RankTransfer/ProductCriterion.lean#L41) derives an eventual mean gap of at least $t^2/2^d$. This argument uses no $T$ lower bound. [`product_criterion`](RankTransfer/ProductCriterion.lean#L70) combines the directions at fixed $0<\delta<1$.

## 4. Quantitative examples

These applications use separate overlap estimates. The main equivalence does not depend on their numerical values.

| Application | Formal route |
| --- | --- |
| Section 5.1, repeated inputs | [`independent_blocks`](RankTransfer/Rate.lean#L103) and [`finite_chi`](RankTransfer/Universal.lean#L67) use error at most $10^{-8}$ per preparation. [`all_pure_near_one`](RankTransfer/Assembly.lean#L61) handles the near-one error window. |
| Lemma 9 and Section 7.1, exact CCZ successes | [`Flagged.moment`](RankTransfer/Flagged.lean#L67) sums over the success count. [`Concentration.rank_bound`](RankTransfer/Concentration.lean#L81) gives the transfer factor. [`face_probability`](RankTransfer/Concentration.lean#L111) and [`face_ccz_floor`](RankTransfer/Concentration.lean#L182) specialize to the face-center state. |
| Proposition 10, approximate $T$ outputs | [`Face.output_eq`](RankTransfer/Face.lean#L48) and [`Face.error_bound`](RankTransfer/Face.lean#L56) check the scalar recursion. [`Flagged.transfer`](RankTransfer/Flagged.lean#L86) and [`Qubits.face_bound`](RankTransfer/Assembly.lean#L73) transfer the estimate. [`check_face.py`](check_face.py) checks the successful branch independently. |

The [assumption table](ASSUMPTIONS.md) gives the precise input for each application. The two eight-copy protocols have different success probabilities and different target states.

## 5. Concrete proofs

**Clifford structure.** [Pauli conjugation](RankTransfer/PauliOrbit.lean) pulls a relative Pauli word through the preparation of one row. A Hadamard mixes the rows. The [two-point calculation](RankTransfer/TwoPoint.lean) handles the basis case, and [LinkedRows](RankTransfer/LinkedRows.lean) transports it back. This proves [closure under slicing](RankTransfer/Slicing.lean), including zero outcomes. The [finite amplitude patterns](RankTransfer/RaySupport.lean) make the set of possible squared overlaps finite. A [reversible preparation](RankTransfer/CliffordBasis.lean) extends the maximizing ray to a basis. [Disjoint register products](RankTransfer/RegisterProduct.lean) supply tensor closure.

**Parity circuit.** [ParityTree](RankTransfer/ParityTree.lean) uses seven CNOT parity checks on disjoint inputs. [ParityState](RankTransfer/ParityState.lean) proves that the accepted amplitudes have the Bloch coordinates of `Face.output`. [ParityTrial](RankTransfer/ParityTrial.lean) measures the last wire on rejection. [ParityBatch](RankTransfer/ParityBatch.lean) collects successes for any number of attempts, retaining the output coefficient for each transcript. [FaceCircuit](RankTransfer/FaceCircuit.lean) converts output coordinates to the translated $T$ basis and constructs `Face.Runs`.

**Variable widths.** [Padding](RankTransfer/Padding.lean) embeds a register by adding zero ancillas. Projection back to that outcome preserves rays and cannot increase error. The two maps prove exact rank equality. A projected stabilizer has norm at most one, so normalization also gives equality of best overlaps. [VariableWidth](RankTransfer/VariableWidth.lean) collects the ancillas across a row, applies the fixed-width criterion, and states the result on the sum of the original widths.
