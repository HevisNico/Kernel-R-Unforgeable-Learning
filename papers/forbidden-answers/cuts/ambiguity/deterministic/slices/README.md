# What must the wires of a general circuit remember?

[Counting proof](count.md) · [Gate elimination and paths](wires.md) · [Checks](check.py) · [Expected output](expected.txt) · [Previous target](../README.md)

**A restriction on every deterministic circuit at the target.** Choose any $v$ distinct gates. Choose either input of each of those gates. On a uniform hidden history, no single pattern of the chosen values can have probability greater than $2^{-(c_a-o(1))u}$, for an explicit $c_a>0$ when $a\ge27$. This holds simultaneously for all choices on a typical host. The last layer may perform an arbitrary computation, and different gates may read the same wire.

This is an information requirement. The size lower bound for unrestricted deterministic circuits still falls short of the target.

## The setting

There are $u$ hidden letters in $A_5$ and $v=u^a$ public products of length $k=3(a-1)$, with $a$ a fixed integer. Choose the ordered rows uniformly subject to distinct indices in each row and distinct unordered supports. Accept every image word and reject every word at distance at least $\lceil v/10\rceil$ from the image. Intermediate answers are free. Count arbitrary binary gates on group symbols, with unrestricted depth and sharing.

Put $\theta=53/59$. The [coefficient to beat](../../calibration.md#a-smaller-sufficient-target-for-m2) is $4\theta=212/59$. Suppose a correct circuit uses at most $(4\theta+o(1))v$ gates. Define

$$
r_a=1-\frac{4\theta-1}{3-3/a},
\qquad
c_a=\frac{r_a}{3(a-1)}\,d_2\left(\frac{1/10}{r_a}\,\middle\Vert\,\frac{59}{60}\right)
\quad(a\ge27),
$$

where $d_2$ is binary relative entropy in bits. The condition $a\ge27$ puts $r_a$ above $(1/10)/(59/60)$.

| Fixed $a$ | $k$ | Lower coefficient $c_a$ in bits per hidden letter |
| --- | --- | --- |
| 27 | 78 | 0.0000020295 |
| 30 | 87 | 0.0000486190 |
| 60 | 177 | 0.0002582836 |
| 100 | 297 | 0.0002242705 |

The constants are small. These are asymptotic statements for each fixed $a$, with no numerical cutoff on $u$.

At $a=60$, if one can select $v$ gates and one operand per gate so that a single pattern occurs on at least $2^{-u/10000}$ of the histories, the circuit needs at least $(3.61075-o(1))v$ gates. Indeed a smaller circuit would leave at most $2.61075v$ binary gates after fixing the pattern. With $K=177/60$ the missing fraction is $1-2.61075/K=0.115$. The [counting estimate](count.md) at this fraction gives an exponent above $0.0001513$, contradicting the assumed frequency. This last numerical size bound requires the frequent pattern.

## Why the conclusion applies anywhere in the circuit

* First bound how many legal histories a short description can accept if it rejects every far input. A constant saving in description length costs an exponential factor in the number of histories. The proof uses several hosts sharing a table of tests, charging the reference letter only once for many products.
* Fixing a pattern on selected operands makes those gates unary or constant. Keep the constraints on the producers of the fixed wires. The resulting predicate still rejects every far input and accepts the specified histories. The remaining binary gates describe that predicate up to a linear number of extra bits.
* Apply the first bound to the second predicate. The proof allows the histories, gates, locations and pattern to depend on the host. It even gives a lower bound on the number of vertex-disjoint paths from the public inputs to the selected operands.

## Testing the proposed route

The [previous argument](../cuts.md) gave a charge when a large part of the circuit could be replaced by a short description on the entire promise. Here one may choose a different restriction on each part of the image. For $a\ge27$, covering all histories while removing $v$ gates per part requires exponentially many such parts at the target.

The new statement survives any prescribed sublinear number of row replacements. The [nearby deterministic examples](../edits.md) therefore satisfy the information requirement too. They rule out a general deduction that every circuit at the target must have a frequent pattern. A distinction specific to the original host is still needed. The [packed example](wires.md#two-controls) also shows how a redundant equality can obstruct local gate removal.

## Relation to other approaches

[Mishra and Santhanam, revision 1](https://eccc.weizmann.ac.il/report/2026/260/) eliminate gates by working with independent parameters behind the public input. Here the independent parameters are hidden group letters, and we condition on subsets that can introduce correlations. [Golovnev and Gurumukhani](https://eccc.weizmann.ac.il/report/2026/195/) study decision trees with local queries. Our adaptive consequence concerns readings of wires in a fixed circuit. Those wires may depend on the entire public word.

[Williams's December 2026 manuscript](https://people.csail.mit.edu/rrw/ai-findings/superlinear-circuits-simpler.pdf) distributes a circuit description across evaluations of a specially constructed function. Its diagonalization uses the behavior of that function on program descriptions. Here the answer between the two promises can be arbitrary. The [linear finite-field tensor representation](../../README.md#consequence-for-the-last-gate) also limits direct use of a tensor volume lower bound for this problem. Neither external lower bound is an assumption of the counting proof.

## Reproduction

Run in this directory with Python 3.10 or later and assertions enabled.

~~~sh
python3 -B check.py > actual.txt
diff -u expected.txt actual.txt
~~~

The [table check](tables.py) compares 13,248 ordered pairs of hosts. The [gate check](wires.py) tests every triple of binary truth tables on one shared-input topology and all 227,664 nonempty accepting subsets across those circuits. It also checks two ways to aggregate masked flags. These examples test the finite inequalities and the restrictions. The asymptotic argument is proposed for independent review.
