# Kernel R · One bit between nine boards

*Research draft for review · 13 December 2026*

[Eleven-page paper](one-more.pdf) · [Argument](NOTE.md) · [Direct M2 compiler](direct.py) · [Nine-cell construction](cells.py) · [Pruning algorithm](prune.py) · [Transcript](results.txt)

Arrange nine CNFs in a square. Shift the rows and columns cyclically in all nine ways. On each board choose any triple of pairs and predict its first gain. A hit means **some** normalized repair supports that answer. The witness, the repair and the position may all change between calls. Every measured triple is eligible.

| Available information | Proposed guarantee |
| --- | --- |
| Public strategy using a fixed spare | At least seven hits whenever any formula is satisfiable. With two or more satisfiable cells it gets all nine. |
| One earlier bit from any successful repair of the unshifted board | Nine compatible answers on the other side. The original history can disagree. |
| Total deterministic polynomial-time rule with at least eight hits whenever exactly one cell is satisfiable | Such a rule exists iff P = NP. There is no uniqueness promise on the assignments within that cell. |

The construction starts with the [M2 pair rule](../README.md) and [rotating gates](../first-bit/frames.py). It avoids the common-witness condition in the [previous table problem](../witness/README.md). Every answer contradicts at least two of the nine hypotheses about a sole satisfiable cell. Eight hits suffice to make **one** safe deletion. The other exclusions on that call must be discarded.

## What is actually bounded

In a separate experiment the program may know the sole satisfiable cell and a witness. Independent public packets determine the two rotations inside the circuit. With at most $\sqrt n$ bits of state and $n\log_2(n)/32$ adaptive packet reads, the proposed bound on average success is $7/9$ plus a term smaller than any inverse polynomial for sufficiently large $n$. Pages 8–11 give the argument, the input convention and the exact missing step. Computing the rotations by a double loop bypasses the bound in polynomial time.

This is a restricted resource result and a conditional SAT reduction. No separation of P and NP or Lean verification is claimed.

[What a repair can forget](../permissions/README.md) studies a family of these nine boards with unrestricted rereads. It gives separate bounds on the public bits needed to compute the earlier gain and to obtain eight compatible answers.

## Reproduction

Run from this directory in a checkout with the sibling folders present. CPython 3.12 and 3.13 use only the standard library. Enable assertions.

```sh
python3 -B run_checks.py > actual.txt
diff -u results.txt actual.txt
```

- [Physical checks](check_physical.py) enumerate covers directly from the port sets. They compare the direct compiler with signed truth tables on 633 marked systems, then compare the nine-cell boards against independent rotating-gate models. The tests include four cases where a different right spare is necessary for the recorded-bit answer. The 324 transfers reuse records from the nine physical locations of a sole true cell.
- [Pruning checks](check_prune.py) enumerate the 511 nonempty patterns of satisfiable cells at the level of row and column choices. The eight-formula reduction test uses **exponential search** to simulate an oracle which fails once per nine promised calls and always abstains outside the promise. To shorten the test it builds only the literal labels during pruning. The physical checks compare those labels with the full compiler. The default [solver](prune.py) supplies full boards to its caller.
- [Packet checks](check_access.py) test all minors on two small matrices, exact phase cancellation and the path partition for a tiny program with repeated queries. They also implement the one-packet product in rotating gates. The 81 inputs with no extra shifts yield 67 hits for the fixed strategy. With both independent shifts the direct count is 567 of 729. The asymptotic argument uses the latter distribution.

The field operations, raw-cover search and signed rows come from the surrounding PR. The tests demonstrate finite instances of the claims. They cannot establish the asymptotic estimates.
