# Kernel R · Certifying the live selector on 92,872 clauses

*Finite certificate and independent check · 12 December 2026*

The [degree-four example](public-recovery-and-pivot-survival.md) leaves all 16 candidates under the original boundary tests. Here a clause-only procedure recovers **selector 15**. It supplies one full assignment and a refutation covering all other selectors at once. The result concerns this family of formulas in the [safe-deletion problem](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/pull/63). The [nine-letter experiment](ordered-blocks.md) has different public inputs.

## 1. Removing 61,560 clauses without touching a selector

Keep DIMACS variables 1 through 4 free. The first is the low bit of the selector. For every other variable propose its strict majority sign, leaving ties unset. Whenever a clause has no proposed true literal, withdraw every proposal touching it. Repeat with a queue. Each withdrawal decreases the number of proposed true literals in the affected clauses. A clause that has reached zero can never regain coverage.

At termination the proposed literals form an **autarky**. Every clause touching a proposed variable already has a true literal. The remaining clauses use none of those variables. Restricting a full model gives a model of the remaining clauses, and adjoining the proposals extends any such model without changing its selector. The [queue procedure](checks/recovery/selector/peel.py) therefore preserves the full selector projection. On the original 43,092-variable input it assigns 40,014 variables and leaves 31,312 clauses.

## 2. One local tree used 48 times

Join two variables when they occur in one clause. Group nonselector variables with identical closed neighborhoods. Use a group when the common neighborhood contains just one variable outside the group. This variable is the port.

The [solver](checks/recovery/selector/recover.py) tries both values of the port on the clauses touching the group. If just one value extends, it retains a local model for that value and a refutation tree for the other. Signed literal colors suggest a renaming. Reuse requires equality of the entire normalized clause set and the marked port after renaming. A color collision alone proves nothing.

In this example one tree with 31 entries serves all 48 copies. Replacing the certified groups by their forced units leaves 112 clauses. The solver produces a complete model for the original formula. It then adds one clause saying at least one selector bit differs from this model. A final tree with seven entries refutes the reduced formula with this clause. This proves uniqueness of the selector. Different assignments to the other variables may remain possible.

## 3. What the checker trusts

The [independent checker](checks/recovery/selector/verify.py) shares only the [DIMACS reader](checks/recovery/selector/dimacs.py) with the solver. It evaluates the full assignment on every original clause. For each learned unit it checks a local refutation with that unit negated, an injective signed embedding and membership of every mapped clause in the original CNF. Every clause used in the final tree must be original or certified. The checker constructs the blocking clause itself from the model. It needs no assumption about the soundness of the preprocessing.

A positive tree entry splits on that variable. Both children are required, positive first. Zero marks a leaf where unit propagation must derive a conflict. The checker rejects missing or extra branches. A solver reaching its search budget or failing to certify uniqueness returns an inconclusive outcome. There is no completeness claim for arbitrary SAT inputs.

## 4. Replay

From [the recovery directory](checks/recovery/README.md), use Python 3.10 or later with assertions enabled. Use a fresh certificate path.

~~~sh
python3 -B make_example.py limit > limit.cnf
python3 -B selector/recover.py limit.cnf limit.json
python3 -B selector/verify.py limit.cnf limit.json
python3 -B selector/check.py
~~~

The [test](checks/recovery/selector/check.py) regenerates the original example and checks all 16 targets under signed scrambling. It also checks three simultaneous overlays on one core, six corrupted certificates and 500 small comparisons with exhaustive projection. All 27 small cases with a unique selector were certified in this run. The [transcript](checks/recovery/selector/results.txt) counts 67 search nodes on the original instance including model search. The original inconclusive result remains a separate regression test.
