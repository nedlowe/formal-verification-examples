"""Optional independent SMT sanity check of the mathematical model.

Install z3-solver==4.15.4.0 and run this file. The formulas are a manual
translation of specs/Lib.antt; this check is not proof of the AnTT file,
the Rattle source, or compiled machine code.
"""
from z3 import And, If, Implies, Ints, Not, Solver, unsat

pa, sa, qa, pb, sb, qb, limit, demand = Ints("pa sa qa pb sb qb limit demand")
inputs = (pa, sa, qa, pb, sb, qb, limit, demand)


def sub(a, b):
    # Mathematical Nat subtraction, not machine-word subtraction.
    return If(a >= b, a - b, 0)


def fill(price, qty, left):
    return If(price <= limit, If(left <= qty, left, qty), 0)


a_first = If(pa < pb, True, If(pb < pa, False, sa <= sb))
fa = If(a_first, fill(pa, qa, demand), fill(pa, qa, sub(demand, fill(pb, qb, demand))))
fb = If(a_first, fill(pb, qb, sub(demand, fill(pa, qa, demand))), fill(pb, qb, demand))
r = sub(sub(demand, fa), fb)

laws = {
    "conservation": And(fa <= qa, fb <= qb, fa + fb + r == demand),
    "limit": And(Implies(fa > 0, pa <= limit), Implies(fb > 0, pb <= limit)),
    "price": And(
        Implies(And(pa < pb, fb > 0), fa == qa),
        Implies(And(pb < pa, fa > 0), fb == qb),
    ),
    "time": And(
        Implies(And(pa == pb, sa <= sb, fb > 0), fa == qa),
        Implies(And(pa == pb, sb < sa, fa > 0), fb == qb),
    ),
    "maximal": And(
        Implies(And(r > 0, pa <= limit), fa == qa),
        Implies(And(r > 0, pb <= limit), fb == qb),
    ),
}

for name, law in laws.items():
    solver = Solver()
    solver.add(*(arg >= 0 for arg in inputs), Not(law))
    verdict = solver.check()
    print(f"{name}: {verdict}")
    if verdict != unsat:
        raise SystemExit(f"Expected no counterexample for {name}; got {verdict}")
