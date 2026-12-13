# Kernel R · What a repair can forget

*Research draft for review · 13 December 2026 · Discrete M2*

[Eleven-page paper](permissions.pdf) · [Argument](NOTE.md) · [Nine-board game](../one-more/README.md) · [Transcript](results.txt)

What must a public reader do to recover **one bit from a successful repair**? Each public mask says which points are permitted. On the test inputs, banning every permitted point preserves all old normalized repairs and all their first gains. Even so, a deterministic polynomial-time reader that works on every input must consult many of those permissions on almost every test input.

## Two tasks with different guarantees

The masks contain $K=8LN$ public bits. There are eight groups of $L$ masks, each with $N$ points. Each point has a ban bit. A permission is a bit whose value is zero. Count distinct permissions consulted, including those read during preprocessing. The reader can keep everything and read any bit again.

| Task | Proposed result |
| --- | --- |
| Given one specific early gain from a successful repair | All nine answers can be made compatible without further mask reads. The cost of reaching that repair is separate. |
| Compute the early bit exactly on every array | At least $6L(k+1)$ distinct permissions on almost all blocked tests. Changing just one mask in any of six groups can flip the bit. |
| Choose any position on every board and guarantee eight compatible answers out of nine on every array | At least four correct answers each require $L(k+1)/2$ permissions on almost all blocked tests. Separate runs pay separately. A shared computation pays for the union of its reads. |

Here $t=2^d$, $N=2^{2(d+1)(d+3)}$, $L=2^{\lfloor\sqrt{t}\rfloor}$ and $k=\lfloor t/(1+\log_2 N)\rfloor$. For each fixed reader, the exceptional probability tends to zero as $d$ increases. Both bounds exceed $K^{1-\epsilon}$ eventually for every fixed $\epsilon>0$. This gives no positive lower bound on the fraction of $K$ read. A reader told in advance that the test distribution is a promise could always use cell zero.

## What makes the argument work

1. [Two parity certificates](parity.py) intersect oddly. Binary elimination finds either a permitted path or a blocker made of bans. The [fixed formula layout](linear_rows.py) keeps exclusions for each answer independent of the masks.
2. A public answer excludes at least two possible winning cells. Two answers excluding the same cell certify that this cell cannot win under the eight-hit guarantee. For the exact bit we can use its value directly.
3. Fix a set of permission leaves in a signed gate proof. Force complementary ban leaves to zero at those points. This turns the proof into a monotone test that can only certify a genuine blocker. The [switching argument](../../../../../../lean/MonoSwitch.lean) bounds the probability that any such fixed choice works. Pages 6–9 derive the estimate and relate the leaves to real indexed reads.

A small circuit can choose among many possible proofs. Reading all masks and solving the linear systems gives all nine answers in polynomial time. **This family does not separate P and NP.** The proof is proposed for review and has no new Lean formalization.

## Reproduction

Run in this directory in a checkout with the sibling folders present. Use CPython 3.12 or 3.13 with assertions enabled. Only the standard library and the repository are needed.

```sh
python3 -B run_checks.py > actual.txt
diff -u results.txt actual.txt
```

- [Parity checks](check_parity.py) compare all 65,536 masks on 16 points with exhaustive search and check larger seeded samples.
- [Group checks](check_groups.py) change each mask separately, test the fixed layout and count possible disjoint exclusions.
- [Gate checks](check_gates.py) test the consistent substitution and show why simply declaring every permission true gives false positives.
- [Board checks](check_boards.py) use a [compact four-point instance](boards.py). They replay physical ports on the single-mask example, read the early gain for all nine winning cells and compare signed assignments and labelled gains on all nine rotations of the eight-mask example.

The finite examples use smaller parameters than the asymptotic proof.
