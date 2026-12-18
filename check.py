"""Independent exact checks for the scalar inequalities and dimension-501 bounds."""

from fractions import Fraction as Q
from itertools import product
from random import Random


def overlap(a, b, c, d):
    return max(0, min(b, d)-max(a, c))


def fiber_distance(a, l, r):
    intersection = overlap(l, r, -1, -a)+overlap(l, r, a, 1)
    return 2*(1-a)+(r-l)-2*intersection


def central_scalar_check():
    rng = Random(20261218)
    checks=0
    for _ in range(5000):
        a,b = (Q(rng.randrange(-64,65),16) for _ in range(2))
        t,s = (Q(rng.randrange(-16,17),16) for _ in range(2))
        r,u = (Q(rng.randrange(12,21),16) for _ in range(2))
        c = Q(rng.randrange(-8,9),16)
        lam = Q(rng.randrange(1,17),128)
        q=(a*r)**2+2*a*b*r*u*c+(b*u)**2-lam*(a*t+b*s)**2
        assert q >= (a*a+b*b)/32
        checks+=1
    print(f"{checks} exact scalar central-section checks (illustrative, not a probability simulation).")


def fiber_check():
    grid = [Q(i,12) for i in range(-18,19)]
    checks=0
    for a,l,r in product(grid,repeat=3):
        if not (Q(1,3)<=a<=1 and l<=r):
            continue
        assert fiber_distance(a,l,r) >= 1-a
        checks+=1
    print(f"{checks} exact interval symmetric-difference checks.")


def dimension_501():
    m=500
    conservative=2*Q(3,4)**m+6*Q(32,35)**((m-1)//2)
    strong=2*Q(3,4)**m+2*Q(4,5)**((m-1)//2)
    distance=Q(1,2)-2*Q(1168,1233)**(m//2)
    assert Q(73,72)/Q(137,128)==Q(1168,1233)
    assert conservative < Q(2,10**9)
    assert strong < Q(2,10**24)
    assert distance > Q(499997,10**6)
    print("Dimension 501: even conservative probability bound < 2e-9; distance > 49.9997%.")
    print("Gaussian moment-generating estimate gives probability bound < 2e-24.")


def rate_witness_check():
    """Exact determinant witnesses for the limiting bad-region supremum."""
    previous = Q(0)
    for k in (16, 32, 64, 128, 256, 512, 1024):
        eta = Q(1, k)
        t = 1 - eta
        a = 1 + t*t/8 - eta
        c = -1 + t*t/8 - eta
        det = a*a - c*c
        assert 0 < t < 1 and 0 < a < 1 + t*t/8
        assert previous < det < Q(1, 2)
        assert det < (2*a*t*t - 2*c*t*t)/8
        assert a-c == 2 and a+c-t*t/4 == -2*eta
        previous = det
    assert Q(81, 64) - Q(7, 8)**2 == Q(1, 2)
    assert Q(9, 32) + Q(7, 8)/4 == Q(1, 2)
    assert Q(1, 2)/Q(81, 64) == Q(32, 81)
    print("Exact determinant witnesses and squared limiting rate 32/81 checked.")


if __name__ == "__main__":
    central_scalar_check()
    fiber_check()
    dimension_501()
    rate_witness_check()
