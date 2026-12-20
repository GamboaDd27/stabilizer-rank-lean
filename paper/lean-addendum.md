# Lean addendum to Section 9

The [manuscript](main.pdf) records the v0.3.0 snapshot. This addendum describes the subsequent proofs and the stronger bounds now checked in Lean 4.37.0. The [assumptions table](../ASSUMPTIONS.md) gives the inputs to each theorem.

## Scope of the formalization

Lean proves Theorem 1 as an equivalence by [finite Steane preparation](../RankTransfer/MainResults.lean) and independently by [exact concentration and catalysis](../RankTransfer/CatalyticTransfer.lean). Both proofs use the concrete Clifford-generated stabilizer rays. Theorem 2 covers variable widths up to a fixed bound on the original register. Its sufficient direction and Corollary 8 use fixed-error T hardness. The converse and the subexponential upper bound for vanishing mean gap require no hardness estimate.

The instrument proofs check completeness on the full input space and branchwise preservation of stabilizer rays, including entangled inputs. They operate on finite matrices. A general compiler from these conditions to adaptive Clifford gate sequences is outside the formalization. The proof of Corollary 8 uses the qubit gap identity and the product criterion. The manuscript's alternative coin construction remains in prose.

## Finite transfer and tensor powers

Write $t_k=|T\rangle^{\otimes k}$. Given $\chi_{1/2}(t_k)\ge 2^{gk}$ at a **single** length, [Proposition 5](../RankTransfer/FiniteTransfer.lean#L88) gives

$$
\chi_\delta(x) \ge \frac{1-\delta^2}{5}
  \prod_{i=1}^k \frac{2^g}{1+2\sqrt{p_i(1-p_i)}}.
$$

Only the probabilities of the translated T basis on the true input must factor. The approximant can be entangled. The [uniform consequence](../RankTransfer/FromHalf.lean#L62) follows by bounding each denominator by $2^{g/2}$ when $g>0$ and $p_i\le (2^{g/4}-1)^2$.

If the same positive exponent holds at **all sufficiently large lengths**, the [stronger formula](../RankTransfer/OverlapConsequences.lean#L18) drops the divisor five for every $k\ge1$. To see why, suppose that for all $j\ge1$ and all vectors $v$ of rank at most $r$,

$$
|\langle\tau^{\otimes j},v\rangle|^2\le C r q^j\lVert v\rVert^2
$$

with a fixed $C\ge1$ and $q\ge0$. Apply this to $v^{\otimes n}$ at length $nj$. Tensor closure gives rank at most $r^n$, so the left side raised to power $n$ is at most $C(rq^j\lVert v\rVert^2)^n$. Any strict violation with $C=1$ would contradict this for sufficiently large $n$. The [tensor-power lemma](../RankTransfer/TensorPower.lean#L88) also handles a zero right side. In the T case, Lemma 4 and the finite threshold supply the initial constant $5\cdot 2^{g k_0}$.

## Catalysis and the face-center state

With a T overlap factor $q\in(0,1)$, one borrowed T doubles the rank budget at most once. Catalysis yields $2j+1$ T states. The squared-overlap factor is therefore at most $2q^{2j+1}\le 2(q^2)^j$. [Removing the constant](../RankTransfer/Catalysis/Fidelity.lean#L59) gives the CCZ factor $q^2$ at every positive length. Thus the [Section 7.2 rate](../RankTransfer/CatalyticTransfer.lean#L29) holds with $C=1$ and the original exponent $g$.

In the opposite direction, any CCZ factor strictly between zero and one yields exponential growth for every fixed pure non-stabilizer by exact concentration. Specializing to T gives fixed-error hardness. Hence the existence of exponential overlap decay for [T](../RankTransfer/CatalyticTransfer.lean#L93) or [CCZ](../RankTransfer/CatalyticTransfer.lean#L83) is equivalent to the fixed-error hardness statement. **These equivalences leave the existence of a positive exponent open within this project.**

For the face-center state, the following factors $B$ each give $\chi_\delta(F^{\otimes m})\ge(1-\delta^2)B^{\lfloor m/8\rfloor}$ for $0\le\delta<1$.

| Route | External hypothesis | Certified lower bound on $B$ |
| --- | --- | --- |
| [Parity, Proposition 10](../RankTransfer/Concrete.lean#L19) | T exponent 0.003403 | 1.000048 |
| [Exact trials and catalysis](../RankTransfer/OverlapConsequences.lean#L79) | T exponent 0.003403 | 1.001396 |
| [Exact trials, Section 7.1](../RankTransfer/FaceTrials.lean#L30) | CCZ exponent 0.013612 | 1.00279 |

The middle row uses the exact success probability $8/27$ and the derived CCZ exponent $0.006806$. Lean bounds $(1-\tfrac{8}{27}(1-2^{-0.006806}))^{-1}$ by rational arithmetic and an exponential inequality. The two numerical hypotheses from the manuscript remain external.
