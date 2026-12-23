#!/usr/bin/env python3
"""Independent exact rational (`fractions.Fraction`) verification of all algebraic
and combinatorial theorems in `PadeHanoiSierpinskiEpidemiology.lean`.

Runs 10,000 deterministic-seed randomized `Fraction` trials plus exact checks of all
five concrete `RatQ` witnesses, the Erdős 5-cohort zero-blind-spot surveillance schedule,
and Frame–Stewart vs. Sierpiński transit/domination inequalities.
"""

import random
from fractions import Fraction


def padeP1(nu: Fraction, w: Fraction) -> Fraction:
    return (1 - nu) + (1 + nu) * w


def padeQ1(nu: Fraction, w: Fraction) -> Fraction:
    return (1 + nu) + (1 - nu) * w


def padeP2(nu: Fraction, w: Fraction) -> Fraction:
    return (2 - nu) * (1 - nu) + 2 * (2 + nu) * (2 - nu) * w + (2 + nu) * (1 + nu) * w * w


def padeQ2(nu: Fraction, w: Fraction) -> Fraction:
    return (2 + nu) * (1 + nu) + 2 * (2 + nu) * (2 - nu) * w + (2 - nu) * (1 - nu) * w * w


def hitLower1(nu: Fraction, w: Fraction) -> Fraction:
    return 1 - padeP1(nu, w) / padeQ1(nu, w)


def hitUpper1(nu: Fraction, w: Fraction) -> Fraction:
    return 1 - (w * padeQ1(1 - nu, w)) / padeP1(1 - nu, w)


def hitLower2(nu: Fraction, w: Fraction) -> Fraction:
    return 1 - padeP2(nu, w) / padeQ2(nu, w)


def hitUpper2(nu: Fraction, w: Fraction) -> Fraction:
    return 1 - (w * padeQ2(1 - nu, w)) / padeP2(1 - nu, w)


def phsPeakFraction(q: Fraction, nu: Fraction) -> Fraction:
    return (q * nu) / (q * nu + 1)


def triRoot(i: int) -> int:
    k = 0
    while (k + 1) * (k + 2) // 2 <= i:
        k += 1
    return k


def frameStewart4(n: int) -> int:
    return sum(2 ** triRoot(i) for i in range(n))


def verify_randomized(n_trials: int = 10_000) -> None:
    rng = random.Random(20261223)
    for _ in range(n_trials):
        nu = Fraction(rng.randint(1, 99), 100)
        w = Fraction(rng.randint(1, 99), 100)
        # 1. Exact Wronskian identity
        wr = padeP1(nu, w) * padeQ2(nu, w) - padeP2(nu, w) * padeQ1(nu, w)
        assert wr == 2 * nu * (1 - nu) * (1 + nu) * (1 - w) ** 3
        assert wr > 0
        # 2. 5-step strict nesting
        lo1, lo2 = hitLower1(nu, w), hitLower2(nu, w)
        hi2, hi1 = hitUpper2(nu, w), hitUpper1(nu, w)
        hom = 1 - w
        assert 0 < lo1 < lo2 < hi2 < hi1 < hom
        # 3. Width contraction
        assert (hi2 - lo2) < (hi1 - lo1)
        # 4. Certified algebraic power soundness
        assert (1 + 3 * w) ** 2 - w * (3 + w) ** 2 == (1 - w) ** 3 > 0
        assert (1 + 10 * w + 5 * w * w) ** 2 - w * (5 + 10 * w + w * w) ** 2 == (1 - w) ** 5 > 0
        assert (1 + 2 * w) ** 3 - w * (2 + w) ** 3 == (1 - w) ** 3 * (1 + w) > 0
        assert (1 + 5 * w) ** 3 - w * w * (5 + w) ** 3 == (1 - w) ** 3 * (1 + 18 * w + w * w) > 0
        # 5. PHS-GEM right-skewed peak fraction < 1/2
        q = Fraction(rng.randint(1, 99), 100)
        pk = phsPeakFraction(q, nu)
        assert 0 < pk < Fraction(1, 2)
        assert q * (1 - pk) - (1 / nu) * pk == 0
        # 6. Variant competition strict ratio monotonicity
        a = Fraction(rng.randint(1, 50), 10)
        b = Fraction(rng.randint(1, 50), 10)
        RA = Fraction(rng.randint(1, 20), 10)
        RB = RA + Fraction(rng.randint(1, 20), 10)
        t = rng.randint(0, 6)
        assert (b * RB ** t) / (a * RA ** t) < (b * RB ** (t + 1)) / (a * RA ** (t + 1))


def verify_witnesses_and_combinatorics() -> None:
    # Witness 1: Seasonal Influenza (R0 = 3/2, w = 2/3, nu = 1/2)
    nu = Fraction(1, 2)
    w = Fraction(2, 3)
    assert hitLower1(nu, w) == Fraction(2, 11)
    assert hitUpper1(nu, w) == Fraction(5, 27)
    assert hitLower2(nu, w) == Fraction(20, 109)
    assert hitUpper2(nu, w) == Fraction(49, 267)

    # Witness 2: Ebola 2014 (R0 = 2, w = 1/2, nu = 1/2)
    w = Fraction(1, 2)
    assert hitLower1(nu, w) == Fraction(2, 7)
    assert hitUpper1(nu, w) == Fraction(3, 10)
    assert hitLower2(nu, w) == Fraction(12, 41)
    assert hitUpper2(nu, w) == Fraction(17, 58)

    # Witness 3: SARS-CoV-2 WT (R0 = 3, w = 1/3, nu = 1/2)
    w = Fraction(1, 3)
    assert hitLower1(nu, w) == Fraction(2, 5)
    assert hitUpper1(nu, w) == Fraction(4, 9)
    assert hitLower2(nu, w) == Fraction(8, 19)
    assert hitUpper2(nu, w) == Fraction(14, 33)

    # Witness 4: SARS-CoV-2 Delta (R0 = 5, w = 1/5, nu = 1/2)
    w = Fraction(1, 5)
    assert hitLower1(nu, w) == Fraction(1, 2)
    assert hitUpper1(nu, w) == Fraction(3, 5)
    assert hitLower2(nu, w) == Fraction(6, 11)
    assert hitUpper2(nu, w) == Fraction(14, 25)

    # Witness 5: US County planar S_4^n frontier (q = 1/2, nu = 1/2) + Mobility Paradox + Erdős 5-cohort
    assert phsPeakFraction(Fraction(1, 2), Fraction(1, 2)) == Fraction(1, 5)
    erdos5 = [(0, 2), (0, 3), (1, 4), (5, 6), (7, 12)]
    assert sum(Fraction(1, m) for _, m in erdos5) == Fraction(4, 3) >= 1
    for t in range(120):
        assert any(t % m == a % m for a, m in erdos5)

    # Frame-Stewart vs Sierpinski transit collapse for n = 4..30
    for n in range(4, 31):
        assert frameStewart4(n) < 2 ** n - 1
        if n >= 7:
            assert 4 * frameStewart4(n) <= 2 ** n - 1


if __name__ == "__main__":
    verify_randomized(10_000)
    verify_witnesses_and_combinatorics()
    print("ALL 10,000 RANDOMIZED FRACTION TRIALS + 5 RATQ WITNESSES + COMBINATORIAL CHECKS PASSED.")
