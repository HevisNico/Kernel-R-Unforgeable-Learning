# Can deterministic decision cost more than one comparison pass?

[What a circuit may discard](cuts.md) · [How many rows must change?](edits.md) · [Random hosts](random.md) · [Checks](check.py) · [Expected output](expected.txt)

**The unrestricted question is open.** We tried to charge the cost of combining the tests in a deterministic circuit, on top of the cost of specifying what they test. The argument crosses the target when a sufficiently large part of the circuit can be described cheaply. The attempt fails for general circuits. There are hosts with essentially the full description cost on which an ordinary deterministic circuit attains the target.

[What must the wires of a general circuit remember?](slices/) removes the assumption on the final stage for a different conclusion. In every circuit at the target, choosing one incoming value at each of any $v$ gates must reveal a linear amount of information about the hidden history.

## The number to beat

Fix $G=A_5$, $v=u^a$ for an integer $a\ge 4$, $\kappa=3(a-1)$ and $D=\lceil v/10\rceil$. A host has $u$ hidden group letters and $v$ ordered products of $\kappa$ distinct letters with distinct unordered supports. Accept the image, reject every word at distance at least $D$ from it and allow either answer in between. A native binary gate is any map $G^2\to G$. Denote the minimum deterministic size over all completions by $C(H)$.

Write $\theta=1-(1/10)/(1-1/60)=53/59$. The [sufficient target](../calibration.md#a-smaller-sufficient-target-for-m2) is a lower bound $(4\theta+\gamma)v$ with positive slack for arbitrarily large fixed $a$, on infinitely many sizes for each such $a$. The coefficient to beat is $4\theta=212/59=3.593220\ldots$.

## Where the attempted proof succeeds

For a uniform random simple host, the [description bound](cuts.md) holds simultaneously at every cut of every circuit, for a decoder fixed before sampling. Write $s$ for total gates. If $t$ gates can be removed and the remaining circuit can be made correct on the promise using $b$ more description bits, then with high probability

$$
s\ \ge\ (3-3/a)\theta v+t-\frac{b}{\log_2 v}-o(v).
$$

For example, the last stage may aggregate arbitrarily shared flags by a symmetric Boolean test. Even a different test that works only on the promise suffices. If this saves the description of $v-o(v)$ gates for $o(v\log v)$ bits, the lower coefficient is $1+(3-3/a)\theta$. **It exceeds $212/59$ for every $a\ge27$.** For $a=30$ it is approximately $3.605085$.

A circuit near the target must therefore leave information in its last $v$ gates. At least $(1-\theta-3\theta/a-o(1))v\log_2 v$ further bits are needed given the earlier gates. This is a restriction on arbitrary deterministic circuits. No argument here makes those last gates cheap to describe.

## Where it fails

Changing one row means replacing its ordered product, at the same public position, preserving simplicity. Write $\sigma(H)$ for the minimum number of hidden indices needed initially to reach every index by repeatedly using a row with one unknown. There is an [exact edit formula](edits.md). From $r\ge\kappa-1$ initial indices the minimum number of changes making this possible is

$$
d_r(H)=\max(0,\sigma(H)-r).
$$

For $r=\kappa-1$ the changed host admits a **deterministic** circuit of size at most $4\theta v+o(v)$. Every host is within $u$ edits of such an example. For a typical host, the [two-sided estimate](random.md) for this particular propagation criterion is

$$
d_{\kappa-1}(H)=\Theta_a\left(\frac{u^{\,1-(a-1)/(\kappa-2)}}{\log u}\right).
$$

The exponent tends to $2/3$ as $a$ increases. A change of this size preserves the counting lower bound, even if the rows are chosen after seeing the host. The deterministic circuit can aggregate just $\theta v+o(v)$ checks. The two coefficients for that architecture are now $(4-3/a)\theta$ and $4\theta$. Their difference tends to zero. Consequently no proof based only on typical description cost and a charge for the final aggregation can force a strict excess on all these hosts.

**A quantitative test for the original question.** A proof of $C(H)\ge(4\theta+\gamma)v$ on a host must accommodate a large change in minimum deterministic size somewhere along a short path of edits. For a typical host with such a lower bound, some single edit along that path reduces size by $\Omega_{a,\gamma}(v\log u/u^{\,1-(a-1)/(\kappa-2)})$. The edited products disclose different information. This observation gives no way to supply those products from the original public input at the same cost.

## Reproduction

Run in this directory with Python 3.10 or later and assertions enabled.

~~~sh
python3 -B check.py > actual.txt
diff -u expected.txt actual.txt
~~~

The checks include a finite search over symmetric tests, a comparison of edit distance by two independent enumerations, and a noncommutative example with both forced answers present. They do not test the asymptotic constants. The arguments are proposed for independent review.
