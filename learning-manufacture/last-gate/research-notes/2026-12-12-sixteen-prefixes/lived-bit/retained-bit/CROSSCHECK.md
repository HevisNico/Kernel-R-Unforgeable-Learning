# Can the two readers supply different parts of the same bit?

[Code](mixed.py) · [Checks](check_mixed.py) · [Transcript](mixed-results.txt) · [Three pins](../opening-reader/THREE-PINS.md)

## 1. What Section 13 already covers

[Section 13 of PR 66](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/pull/66) already gives a family on which the full opening reader, including its join, learns exponentially many conflicts. It also distinguishes a proof of the designated opening from a safe deletion elsewhere. This note uses the same distinction.

| Question | Three pins | Retained relations |
| --- | --- | --- |
| What does the proposed lower bound count? | At least $27^{k-1}$ learned failures on the three-selector family. The parity variant also gives a separate RUP length argument. | At least $d^k$ learned failures on repeated $d$-vertex critical graphs. A second argument counts clauses at a specific interface. |
| What survives a failure? | Checked local clauses on original writer IDs and parity equations. | Impossibility of a trigger, sometimes through an identity between two unknown row labels. |
| What does the new comparison establish? | The existing `hybrid` succeeds on its direct and network controls. | The additional rules solve several controls on which `hybrid` abstains. In a combined instance both types of evidence contribute. |

The two bases in the first row measure differently sized groups. Comparing them numerically would give no ordering of the methods. The interface lower bound allows auxiliary bits and counts clauses representing a relation on **all row inputs**. It cannot be used as a lower bound on RUP proofs of a particular opening.

## 2. Compare partial algorithms first

The ordinary [opening reader](../opening-reader/reader.py) can keep searching. For a fair comparison, [`infer`](mixed.py) never calls `choose` or `lift`. It returns a conditional forced bit or abstains. A bit is justified if every full repair starting with one of the designated lessons must choose that order. Existence of a repair is checked separately on the positive examples.

All rows below use the original compiler and the public `N0,N1` conflict order of [pin_family.py](../opening-reader/pin_family.py). The two columns run on identical supports, deletion and opening IDs. The second runs the new exclusions with the same final propagation and binary linear solve but without the local three-pin lines.

| Public input | Ports | Section 13 hybrid | Exclusions with final solve |
| --- | ---: | ---: | ---: |
| Two groups, direct mark | 34,431 | 1 | abstain |
| Two groups, mark across the four-vertex network | 34,911 | 1 | abstain |
| Triangle | 3,211 | abstain | 1 |
| Seven rows with consecutive links | 8,951 | abstain | 1 |
| Eleven-row cycle with copies | 13,391 | abstain | 1 |
| Two joined eleven-row pieces | 32,791 | abstain | 1 |

These are concrete differences between programs. There is no claim of separation between unrestricted proof systems. In particular a failed call to `hybrid` does not exclude other RUP proofs.

## 3. Carry both facts to a common mark

The joint example has two disjoint sources.

- The direct two-group formula in Section 13 forces $X=1$.
- One group built from two joined eleven-row pieces in [the equality experiment](EXCLUSIONS.md#4-retaining-a-relation-across-a-failed-trial) uses the negative marked literal. It forces $Y=0$.

Add the four clauses excluding the odd patterns of $(X,Y,M)$. Equivalently $M=X\oplus Y$. Compile with $M$ as the designated bit. The only possible value is one. Each source supplies a model, so this value is live. Only the test generator sees the split into sources.

**Why the combination is sound.** Projection uses `keep_ids=True`. First run the Section 13 derivation and check its lines on the original exact-one rows. Separately, renumber the projected variables densely, retaining the bijection with original IDs. Eliminate low-incidence coordinates using the published exact projection. Every model of the original system restricts to a model of these guards. Thus a verified exclusion on a surviving variable is also valid on the corresponding original variable. Undo the renumbering, preserving the sign. Eliminating a coordinate never licenses a statement about its forgotten value.

Pass the raw checked lines and the translated units back to the same clause system. Remove repeated occurrences of a literal within a clause, propagate units, and use the Section 13 parity calculation. A contradictory or unsupported calculation can abstain. Each step has polynomial cost. Only the local RUP lines are checked directly by `check_steps`. The other units rely on the projection and exclusion arguments. The procedure does not issue a pure RUP proof of the joint result.

| Evidence enabled | Answer on original order |
| --- | --- |
| Published `hybrid` | abstain |
| Local lines alone with the common final solve | abstain |
| Retained exclusions alone with the common final solve | abstain |
| Both, with the equality pass disabled | abstain |
| Both, including equality across cuts | **1** |

The successful run uses **26 checked local lines and 30 trigger exclusions**. The latter count includes distinct triggers sharing a row table. It is not a count of 30 independent observations.

| Catalogue | Ports | Lessons | Original order | Reversed order |
| --- | ---: | ---: | ---: | ---: |
| Base | 67,291 | 74,022 | 1 | 0 |
| Both safe-deletion transformations | 302,813 | 309,544 | 1 | 0 |

Reversing the pair changes the returned index while retaining the same writer. The test replays a separately constructed cover on the base recording and its transported cover after both splits. It checks which original blocked lesson the discarded copy represents.

## 4. Keep the free-deletion question separate

With the artificial opening row removed, the one-line exclusion of `R1` from Section 13 also works here and translates through the splits. The example therefore lies **outside** the restricted open domain in Section 8 of [Three pins](../opening-reader/THREE-PINS.md#8-the-selector-can-escape-the-example). Any safe deletion is easier on this input than the designated proof might suggest.

The code also tests the two-cover example from that section. All eleven blocked lessons occur in one of the two covers. The partial procedure abstains on all six ordered conflicts. A selector could still delete either member of a conflict there.

On the ordinary 9,912 small truth tables the combined partial procedure abstains every time, including on 2,850 forced inputs. For nonvacuous checks, the suite also uses 27 parity systems and 128 signed two-row controls. It returns the forced side on eight parity controls and two signed controls, with both signs represented. It misses six other forced signed controls. Truth tables are computed independently. Neither the finite checks nor the proofs for these families give a general polynomial selector.
