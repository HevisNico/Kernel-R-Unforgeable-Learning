# Clause damage and branch masks

Start with [Where union closure helps choose a branch](union.md), especially sections 1, 4 and 6. A single bit is feasible under the promise. There may be many witnesses for that bit. Every procedure can abstain.

| Note | Input | Certificate |
|---|---|---|
| [Branch transfers](../branch-transfers.md) | Exact-one rows, zero-based columns | Rewrite fixed coordinates or justify output rows by source rows |
| [Comparing clause damage](damage.md) | Signed CNF, one-based indices | Compare spans of violation indicators |
| [Union closure](union.md) | Signed CNF, one-based indices | Find one mask satisfying local tables certified by bounded-width resolution |
| [Pinned XOR lists and mixed unary maps](../transfer-width/mask-lists.md) | Signed CNF, one-based indices | Encode both outputs of each unary map and solve a restriction by 2-SAT |

The first note counts supporting source rows. The third counts literals per proof clause. Bounds in these measures are different.

## Reproduce the results

From this directory, use Python 3.10 or later with assertions enabled. The [offline runner](verify.py) needs the parent directory's transfer files. It runs all three suites and checks 11 inputs, including the five saved extended outputs.

```sh
python3 -B verify.py
python3 -B damage.py --json < examples/opposite.json
python3 -B union.py < examples/opposite.json
python3 -B union.py --extended < examples/mixed.json
```

For [opposite](examples/opposite.json), the rank test abstains. Neither side has a width-three refutation. XOR from zero flips indices 5, 15, 25, 35 and 45, yielding orientation one. For [mixed](examples/mixed.json), only the pure-literal policy succeeds among the four attempts.

Run [check_union.py](check_union.py) separately to reproduce the [union log](union-results.txt). The [generators](families.py) build the separating families and the reduction in section 5. The [damage note](damage.md) documents the optional reference simulator check.

## JSON interface

Both programs take `clauses` and a positive `mark`. Each literal is a nonzero signed integer. Indices may be sparse. [damage.py](damage.py) accepts one to three literals per clause. [union.py](union.py) also accepts empty clauses, which are always false, and drops tautologies. Its optional `width` defaults to three. Saturation is polynomial for fixed width.

- `orientation` is the retained bit under the promise. A JSON `null` means abstention. The bit alone does not establish the promise.
- In the default union mode, `raw_union` reports closure of the paired damage image. The directional fields `from_0` and `from_1` report XOR searches. The mark changes separately.
- With `--extended`, the policies `xor`, `one` and `zero` flip selected bits or set them to one or zero. Other coordinates remain unchanged. The `pure` policy lists signed assignments, positive for one and negative for zero.
- `refutation` means the source alone yields a contradiction. This counts as `inclusion` even without a mask. A failed search leaves feasibility unresolved. Section 3 explains the method names.

The saved `*.result.json` outputs use five objects, four colors and width three. The three `triangles-*.json` files reproduce the rank examples. The tests illustrate the paper arguments and do not resolve P versus NP.
