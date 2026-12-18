# v0.3.0 · Products of distinct states and exact CCZ concentration

The new theorem `RankTransfer.Products.product_criterion` treats products whose pure factors may differ at every position and length. For blocks of fixed width and any fixed Euclidean error strictly between zero and one, exponential approximate rank is equivalent to an eventual positive lower bound on the mean infidelity to a nearest stabilizer, assuming T-state hardness and the structural and operational inputs in the README.

The converse uses a finite upper bound and needs only the basis laws. The forward implication uses continuity, a compact cover and selection of disjoint groups. The manuscript handles padding to a common width.

The separate theorem `RankTransfer.Concentration.face_ccz_floor` gives a factor of at least 1.00279 per eight face-center inputs under the CCZ overlap and protocol hypotheses. It uses the concentration protocol of Rizzo and Leone. The earlier parity example remains available with its own assumptions.

Run `bash verify.sh` to build and audit 52 declarations. See [README.md](README.md) for verification details, citations, AI assistance and the exact limits of the formalization.
