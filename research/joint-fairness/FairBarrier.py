"""Exact check of the 10-agent extension obstruction. Run with Python 3."""
from itertools import combinations


def require(condition):
    if not condition:
        raise AssertionError("failed certificate check")


# Double every value so all computations use integers.
V, initial = {}, {}
pairs = ("xy", "xz", "yz")
for s, t in (("A", "B"), ("B", "A")):
    r, q = s+"R", s+"Q"
    initial[r] = frozenset(s+c for c in "hlr")
    initial[q] = frozenset(s+c for c in "xyz")
    V[r] = {a: 20 for a in initial[r]}
    V[r]["g"] = 19
    V[q] = {a: 20 for a in initial[q]}
    V[q].update({"g": 32, t+"h": 32})
    for ij in pairs:
        p = s+ij
        initial[p] = frozenset(p+c for c in "12")
        V[p] = {a: 30 for a in initial[p]}
        V[p].update({s+c: 36 for c in ij})
        V[p].update({"g": 28, t+"h": 28})
        V[r].update({a: 42 for a in initial[p]})

goods = frozenset().union(*initial.values(), {"g"})
require(len(goods) == 25 and len(initial) == 10)


def value(i, B):
    return sum(V[i].get(a, 0) for a in B)


def fair_to(i, own, B):
    # Minimize the remainder for EF1 and maximize it for EF2X.
    w = sorted(V[i].get(a, 0) for a in B)
    return max(sum(w[:-1]), sum(w[2:])) <= value(i, own)


def fair(X):
    return all(fair_to(i, A, B) and (i == j or A.isdisjoint(B))
               for i, A in X.items() for j, B in X.items())


require(fair(initial))
require(all(value(i, B) == 60 and V[i]["g"] <= 60 for i, B in initial.items()))
complete = initial.copy()
complete["AR"] = (initial["AR"] - {"Al"}) | {"Axy1"}
complete["Axy"] = (initial["Axy"] - {"Axy1"}) | {"Al", "g"}
require(fair(complete) and goods == frozenset().union(*complete.values()))
require(all(value(i, B) == {"AR": 82, "Axy": 58}.get(i, 60)
            for i, B in complete.items()))


# Deleting a good worth zero to its owner preserves all utilities.
# For each observer both remainder sums above can only decrease.
def bundles(i):
    for k in range(len(V[i]) + 1):
        for T in combinations(V[i], k):
            if value(i, T) >= 60:
                yield frozenset(T)


choices = {i: list(bundles(i)) for i in V}
order = sorted(V, key=lambda i: len(choices[i]))


def enumerate_fair(X, free):
    if len(X) == len(order):
        yield X.copy()
        return
    for j in order[len(X):]:
        if value(j, free) < 60:
            return
    i = order[len(X)]
    for B in choices[i]:
        if B <= free and all(fair_to(i, B, A) and fair_to(j, A, B)
                             for j, A in X.items()):
            X[i] = B
            yield from enumerate_fair(X, free - B)
            del X[i]


require(list(enumerate_fair({}, goods)) == [initial])
# Restoring goods deleted in the reduction can now only restore g.
for i in V:
    require(not fair({**initial, i: initial[i] | {"g"}}))
print("Unique fair partial allocation above the floors. Complete witness verified.")
