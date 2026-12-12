# Kernel R · Nine slots and one exact loss

[Nine slots and one exact loss](../../nine-slots-and-one-exact-loss.md) proposes a compiler for hypothesis S. [Six pulse slots suffice for quadratic transfer](../../six-pulse-slots.md) gives a separate coefficient argument. Equation numbers below refer to the first note.

## What to review first

- **Sections 2–8** propose a proof of hypothesis S in [one-exact-loss.md](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/bc5e68ddf77c7c42811c94e40be10691b5f804a7/learning-manufacture/last-gate/research-notes/2026-12-12-witness-search/one-exact-loss.md). The same prefix must work with every later choice of extra observations. In (11), the mixed differences must vanish over the full space of independent masks.
- **Sections 9–14** combine this with raw row-degree transfer and a variant of the public table argument. The tables must work for all small fixed-row restrictions. The minimax implication changes the polynomial budget.
- **Sections 15–18** define a random public function of bounded row degree using seven additional one-bit slots. A table draw must work for every solver of the given size. The selected-cell identity for intermediate products is only used on the selected layer. The remaining exclusion is stated in (22).
- **Sections 19–20** can be read independently. For a particular selector, even arbitrary single-call functions need exponentially many terms in an anchored XOR. Two anchored calls already suffice with OR. The true-pin construction of this selector uses evaluations of the pin.

The existence of a law below the inverse-budget threshold for unrestricted polynomial traces remains open. The arguments do not settle P versus NP. The asymptotic table constructions are nonuniform. The constants in the existence bounds make direct large-scale tabulation impractical.

## Reproduce the checks

Use Python 3.10 or later with assertions enabled and no external dependencies. From this directory run

```bash
python3 run_checks.py
python3 compiler.py
```

The runner launches seven programs and compares their output to the seven recorded transcripts. The second command compiles a four-input product as a worked example. Finite tests do not certify the proofs.

| Program | Scope |
| --- | --- |
| [check_lifts.py](check_lifts.py) | Exhaustive binary weight systems for one module and a composed triple unit |
| [check_ranks.py](check_ranks.py) | Exact algebraic normal forms and quadratic ranks, including the 16-point graph with the extra observation bd |
| [check_slots.py](check_slots.py) | Small slot-space rank, a two-slot control, randomized composition, repeated and null slots |
| [check_public.py](check_public.py) | Decoder fibers, gluing with fixed rows, sparse tables on and off the layer, prescribed output coordinates, graph ranks and greedy covers |
| [check_choice.py](check_choice.py) | All 16 returned table pairs, mixed-position XOR distances for M equal to 2, 4 and 6, and the OR control |
| [check_six.py](check_six.py) | Coefficient tests, 15,625 code tuples, six pulse slots and seven optional direct bits |
| [check_threshold.py](check_threshold.py) | [Mask threshold](../../mask-threshold.md), 407 independent columns, 16,380 block checks and the independent guard of rank 29 |

## Circuit representation

[compiler.py](compiler.py) records each observed product, with XOR combinations represented as bitsets of wire indices. Wire zero is the constant one. A word stores the linear form, two pairs and one triple of (9). The compiler exposes independent blocks before replacing them by slots. It implements the mask generators and the final product. It does not search for the existential public tables on a full host.

```python
from compiler import Circuit, Word

c = Circuit(3)
a, b, d = [Word(c.raw(i)) for i in range(3)]
first = c.logical("and", a, b)
out = c.logical("xor", first, d)
readout = c.finish(out)
slotted, final, width, payload = c.with_slots(readout)
for x in range(8):
    value = final.value(slotted.evaluate(x))  # all slot inputs zero
    assert value == (int(x & 3 == 3) ^ (x >> 2))
```

For the 16-slot variant, pass the ordered seven linear forms to the optional `ports` argument of `with_slots`. The last seven input bits prescribe their values. See `check_coordinates` in [check_public.py](check_public.py).

Pass `count=6` to `with_slots` to use the supplement. With the seven additional ports the resulting interface has thirteen slots. The default remains nine pulse slots, or sixteen slots with those ports. The public tables used in the asymptotic argument are existential.
