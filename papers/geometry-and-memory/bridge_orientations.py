#!/usr/bin/env python3
"""Exhaustive checks for the orientation criterion and four-state twist.

Run with Python 3.8 or later. No third-party packages or input files are needed.
Each edge of an undirected simple graph is absent, forward, or backward.
Gamma is the gcd of signed cycle sums, with gcd of the empty set equal to zero.
"""

from collections import Counter
from itertools import combinations, permutations, product
from math import gcd


def check(condition, message):
    if not condition:
        raise AssertionError(message)


def all_cycles(vertices):
    """List simple cycles once by fixing the least vertex and traversal order."""
    for length in range(3, len(vertices) + 1):
        for subset in combinations(vertices, length):
            for tail in permutations(subset[1:]):
                if tail[0] < tail[-1]:
                    cycle = subset[:1] + tail
                    yield tuple(zip(cycle, cycle[1:] + cycle[:1]))


def forest_potential(vertices, arcs):
    """Integrate edge signs over a spanning forest and return the residual gcd."""
    adjacency = [[] for _ in vertices]
    for u, v in arcs:
        adjacency[u].append((v, 1))
        adjacency[v].append((u, -1))
    potential = {}
    components = 0
    for root in vertices:
        if root in potential:
            continue
        components += 1
        potential[root] = 0
        todo = [root]
        while todo:
            u = todo.pop()
            for v, sign in adjacency[u]:
                if v not in potential:
                    potential[v] = potential[u] + sign
                    todo.append(v)
    gamma = 0
    for u, v in arcs:
        gamma = gcd(gamma, potential[u] + 1 - potential[v])
    return components, gamma, potential


def direct_gamma(cycles, arcs):
    """Independent calculation using every simple cycle of the underlying graph."""
    oriented = set(arcs)
    gamma = 0
    for cycle in cycles:
        signed_sum = sum(1 if arc in oriented else -1 for arc in cycle)
        gamma = gcd(gamma, signed_sum)
    return gamma


def minimum_coloring(vertices, edges):
    for k in range(1, len(vertices) + 1):
        for tail in product(range(k), repeat=len(vertices) - 1):
            colors = (0,) + tail
            if all(colors[u] != colors[v] for u, v in edges):
                return k, colors
    raise AssertionError("A simple graph must admit the all-distinct coloring.")


def five_vertex_check():
    vertices = tuple(range(5))
    possible = tuple(combinations(vertices, 2))
    cycles = tuple(all_cycles(vertices))
    check(len(cycles) == 37, "Incorrect list of cycles in K5")
    graphs = Counter()
    orientations = Counter()
    all_one = Counter()
    gamma_counts = Counter()
    connected_gamma_counts = Counter()
    seen = set()
    for mask in product((False, True), repeat=len(possible)):
        edges = tuple(e for e, present in zip(possible, mask) if present)
        present = set(edges)
        subcycles = tuple(c for c in cycles if all(
            (u, v) in present or (v, u) in present for u, v in c))
        chi, colors = minimum_coloring(vertices, edges)
        n_components, _, _ = forest_potential(vertices, edges)
        connected = n_components == 1
        gammas = []
        for signs in product((1, -1), repeat=len(edges)):
            arcs = tuple(edge if sign == 1 else edge[::-1]
                         for edge, sign in zip(edges, signs))
            check(arcs not in seen, ("Duplicate orientation", arcs))
            seen.add(arcs)
            components, gamma, potential = forest_potential(vertices, arcs)
            check(components == n_components, ("Component mismatch", arcs))
            check(gamma == direct_gamma(subcycles, arcs), ("Gcd mismatch", arcs))
            gammas.append(gamma)
            gamma_counts[gamma] += 1
            if connected:
                connected_gamma_counts[gamma] += 1
            # A nonunit gcd has a concrete coloring witness. Zero admits modulus 2.
            if gamma != 1:
                d = gamma or 2
                residues = tuple(potential[u] % d for u in vertices)
                check(all((residues[v] - residues[u]) % d == 1 for u, v in arcs),
                      ("Bad directed-cycle map", arcs))
                coloring = tuple(2 if d % 2 and a == d - 1 else a % 2
                                 for a in residues)
                check(all(coloring[u] != coloring[v] for u, v in edges),
                      ("Bad recovered coloring", arcs))
        # Test the universal quantifier directly. A numerical minimum is insufficient.
        universal = all(g == 1 for g in gammas)
        check(universal == (chi >= 4), ("Universal criterion failed", edges, chi))
        check(any(g == 1 for g in gammas) == (chi >= 3),
              ("Existential criterion failed", edges, chi))
        if chi <= 3:
            witness = tuple((u, v) if (colors[v] - colors[u]) % 3 == 1
                            else (v, u) for u, v in edges)
            check(direct_gamma(subcycles, witness) % 3 == 0,
                  ("Coloring failed to give a bad orientation", edges))
        if connected:
            graphs[chi] += 1
            orientations[chi] += len(gammas)
            all_one[chi] += int(universal)

    check(len(seen) == 3 ** 10, "Incomplete orientation enumeration")
    check(sum(graphs.values()) == 728, "Wrong number of connected graphs")
    print("Five labelled vertices, including all subgraphs of K5")
    print("Underlying graphs:", 2 ** len(possible))
    print("Distinct orientations, including missing edges:", len(seen))
    print("Connected underlying graphs:", sum(graphs.values()))
    print("Orientations of connected graphs:", sum(orientations.values()))
    print("Connected graphs by chromatic number")
    print("chi   graphs   orientations   graphs with gamma = 1 for every orientation")
    for k in sorted(graphs):
        print(f"{k:3d} {graphs[k]:8d} {orientations[k]:14d} {all_one[k]:16d}")
    print("Gamma frequencies over orientations")
    print("gamma       all     connected")
    for g in sorted(gamma_counts):
        print(f"{g:5d} {gamma_counts[g]:9d} {connected_gamma_counts[g]:13d}")
    print("PASS  All simple-cycle gcds agree with spanning-forest residual gcds.")
    print("PASS  Every orientation has gamma = 1 iff chi >= 4.")
    print("PASS  Some orientation has gamma = 1 iff chi >= 3.")
    print("PASS  Every three-colorable graph has a witness with 3 dividing gamma.")


def triangle_check():
    # Encode F_2^2 by two-bit integers. Addition and subtraction are XOR.
    states = tuple(range(4))
    alpha = (0, 2, 3, 1)

    def power(x, exponent):
        for _ in range(exponent % 3):
            x = alpha[x]
        return x

    check(all(alpha[x ^ y] == alpha[x] ^ alpha[y] for x in states for y in states),
          "Twist is not additive")
    check(all(alpha[alpha[alpha[x]]] == x for x in states) and alpha[1] != 1,
          "Twist does not have order three")
    check(len({x ^ alpha[x] for x in states}) == 4,
          "A group difference must be constant on the diagonal")
    triples = tuple(product(states, repeat=3))
    vertices = tuple(range(3))
    edges = tuple(combinations(vertices, 2))
    counts = Counter()
    movie_checks = 0
    for signs in product((1, -1), repeat=3):
        arcs = tuple(e if s == 1 else e[::-1] for e, s in zip(edges, signs))
        _, gamma, potential = forest_potential(vertices, arcs)

        def good(x):
            return tuple(x[v] ^ x[u] for u, v in arcs)

        def twisted(x):
            return tuple(x[v] ^ alpha[x[u]] for u, v in arcs)

        baseline = Counter(map(good, triples))
        alternative = Counter(map(twisted, triples))
        check(len(baseline) == 16 and set(baseline.values()) == {4},
              ("Wrong ordinary law", arcs))
        counts[gamma] += 1
        if gamma == 1:
            check(len(alternative) == 64 and set(alternative.values()) == {1},
                  ("Transitive twist must be uniform on all triples", arcs))
            continue
        check(gamma == 3, ("Unexpected triangle gcd", arcs))
        colors = tuple(potential[v] % 3 for v in vertices)

        def renamed(x):
            return tuple(power(x[v] ^ x[u], colors[v]) for u, v in arcs)

        for x in triples:
            transformed = tuple(power(x[v], colors[v]) for v in vertices)
            check(twisted(transformed) == renamed(x), ("Bad conjugacy", arcs, x))
        check(Counter(map(renamed, triples)) == alternative, ("Law mismatch", arcs))
        # Independent check on full two-frame laws. Site i retains with
        # probability 1/d_i. The stationary joint weights use the common
        # denominator 4^3 * product_i(4*d_i), so integer arithmetic is exact.
        ordinary_movie = Counter()
        twisted_movie = Counter()
        for x, z in product(triples, repeat=2):
            weight = 1
            for i, d in enumerate((2, 3, 4)):
                weight *= d - 1 + 4 * (x[i] == z[i])
            ordinary_movie[renamed(x), renamed(z)] += weight
            twisted_movie[twisted(x), twisted(z)] += weight
        check(sum(ordinary_movie.values()) == 4 ** 3 * 8 * 12 * 16,
              "Incorrect probability normalization")
        check(ordinary_movie == twisted_movie, ("Two-frame law mismatch", arcs))
        movie_checks += 1
    check(counts == {1: 6, 3: 2}, "Incorrect triangle orientation counts")
    print()
    print("Four-state twist on all eight triangle orientations")
    print("PASS  The twisted channel has four distinct diagonal values.")
    print("PASS  Six transitive orientations have support sizes 16 vs 64.")
    print("PASS  Two cyclic orientations have identical renamed one-frame laws.")
    print("PASS  Exact two-frame law comparisons at retentions 1/2, 1/3, 1/4:",
          movie_checks)


if __name__ == "__main__":
    five_vertex_check()
    triangle_check()
