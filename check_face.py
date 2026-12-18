"""Independent exact check of the eight-copy success branch, using SymPy.

Column order is lexicographic. P is even-parity projection and CNOT decoding.
The input is unnormalized until the last probability calculation. No symbolic
Bloch recurrence or floating-point test is used as a proof of an equality.
"""
from sympy import I, Matrix, Rational, eye, kronecker_product as kron, simplify, sqrt, N


def reduce_matrix(M):
    return M.applyfunc(lambda entry: simplify(entry.expand()))


def same(A, B):
    assert reduce_matrix(A - B).is_zero_matrix is True


def squared(v):
    return simplify((v.H * v)[0].expand(complex=True))


def main():
    X = Matrix([[0, 1], [1, 0]])
    Y = Matrix([[0, -I], [I, 0]])
    Z = Matrix([[1, 0], [0, -1]])
    H = Matrix([[1, 1], [1, -1]]) / sqrt(2)
    S = Matrix.diag(1, I)
    R = H * S.H
    P = Matrix([[1, 0, 0, 0], [0, 0, 0, 1]])
    odd = Matrix([[0, 1, 0, 0], [0, 0, 1, 0]])
    same(P.H * P + odd.H * odd, eye(4))
    same(R.H * R, eye(2))
    for axis, image in zip((X, Y, Z), (Z, X, Y)):
        same(R.H * axis * R, image)
    ratio = (sqrt(3) - 1) * (1 + I) / 2
    f = Matrix([1, ratio])
    norm = squared(f)
    for axis in (X, Y, Z):
        assert simplify((f.H * axis * f)[0] / norm - 1/sqrt(3)) == 0
    # These are 2 x 16 maps, built from the actual Clifford and projection matrices.
    left = X * R * P * kron(P, P)
    right = R * P * kron(R * P, R * P)
    W = P * kron(left, right)
    assert W.shape == (2, 256)
    same(W * W.H, eye(2))
    amps = Matrix([ratio**j.bit_count() for j in range(256)])
    out = reduce_matrix(W * amps)
    prob = simplify(squared(out) / norm**8)
    assert prob == Rational(35, 648)
    T = Matrix([1, (1+I)/sqrt(2)])/sqrt(2)
    bad = simplify(squared((Z*T).H * out) / squared(out))
    expected = (1 - (28*sqrt(3)+1)/(35*sqrt(2)))/2
    assert simplify(bad - expected) == 0
    assert (bad < Rational(5261, 10**10)) == True
    print('Exact 2 x 256 Kraus check passed.')
    print('Probability of the all-even outcome =', prob)
    print('Conditional T infidelity =', expected, '=', N(bad, 15))
    # Exact recurrence values for the independent numerical audit of the 15-to-1 example.
    # Store the squared polarization so that the recurrence stays rational.
    u = Rational(2, 3)
    for j in range(4):
        print('15-to-1 error after', j, 'round(s) =', N((1 - sqrt(u))/2, 14))
        u = u**7 * (15 + u**4)**2 / (1 + 15*u**4)**2


if __name__ == '__main__':
    main()
