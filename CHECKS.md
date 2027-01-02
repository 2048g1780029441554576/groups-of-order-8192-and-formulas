# What was checked, and what was not

[Back to the overview](README.md)

No mathematician has reviewed this work. Apart from the results listed under [Lean](#lean), everything rests on written proofs and on computer calculations.

A group of prime-power order is cut into layers by a canonical series. The list of layer sizes is its **profile**. Groups with different profiles are never isomorphic, so each profile is counted separately.

## Programs for order 8192

The original work and the programs in this repository are different things:

| | Profiles counted | How often |
|---|---|---|
| Original work | all 309 | twice each, with agreeing results |
| [`computation/`](computation), without GAP | all 309 | once each in a normal run |
| [`8192-recompute/`](8192-recompute), with GAP | all 309 | 167 by more than one method, 142 by one |

All of them give the same 309 numbers. They share parts of the counting code, so they are not fully independent.

## The other orders

The [quotient table](results/quotients.csv) lists all 112 contributions.

| Order | Reported count | Level of agreement in the original computations |
|---:|---:|---|
| 2304 | **15,756,178** | Three computations for each part. All 11 normal-case totals and 253 nonnormal keys agree. **A published count differs.** |
| 4608 | 9,880,287,690 | Two independent computations for each part, compared on 11 normal-case totals and 454 nonnormal keys. They share the quotient list, structural results and libraries. |
| 6400 | 16,321,501 | Both methods agree on 245 nonzero quotient and core profile pairs. |
| 6912 | 195,304,244 | Both methods agree on 583 such pairs. |
| 7680 | 18,517,111,304 | All 10 quotient totals agree. Four terms reuse earlier counts. The 200 individual profile rows in method A remain provisional. The nonsolvable subtotal of 99,926 matches the published table used in the paper. |
| 8748 | 177,044 | Both methods agree on 60 nonzero quotient and core profile pairs, giving 25,221 + 31,706 + 120,117. |
| 9216 | 109,103,274,336,956 | All 11 quotient totals and 22 contributions split by normality agree. Some parent data, stabilisers and code are shared. Some individual profiles remain provisional. |

## Agreement and its limits

Two independent computations of a step can still have **shared foundations**. For example, the fixed-factor methods use the same decomposition by the largest normal prime-power subgroup and the same small-group catalogues. Agreement cannot rule out errors in those inputs. The prime-square formula also reuses parts of the individual calculations.

- **8192.** The original work counted every one of the 309 [profiles](results/8192/profiles.csv) twice, and both counts agree. For the nine two-layer profiles the included code recomputes the numbers by two methods. Some other comparisons share classifications, parent lists, stabilisers or code. A fully blind comparison was not established.
- **2ⁿ·m.** The two computations agree on all 2,379 fixed-image coefficients and 2,084 rational weights. They share the structural decomposition, classification results, small-group libraries and some earlier computations. The summation formula holds for all n ≥ 0. The supplied numerical tables stop at nine.
- **2ⁿ·p².** Marked extensions and presentations with prescribed generator images give the same base values and corrections. They share some smaller counts and catalogues. Only part of the underlying profile data was compared directly. At order 49,928 the paper obtains **42**, while the external table used for comparison gives **41**. Section 2 gives the hand count.
- **3ⁿ·p.** Both computations agree on 933 profile counts and all 101 coefficients. Some parent data and linear algebra are common to both. The 1,513 finer entries recording fixed dimensions were cross-checked only in part.

## Lean

The [general Hölder formula](lean/Hoelder/Hauptsatz.lean) is proved. For evaluations with supplied tables the link to those numbers is **only statement-level in Lean**. The required row equalities are hypotheses. The [separate proof of g(48) = 52](lean/Summe48.lean) needs no such hypotheses. The large numerical counts have no Lean proof here.

## Order 2304

Our result exceeds **15,756,130** in [arXiv:1306.4239v2, Section 6.1](https://arxiv.org/abs/1306.4239v2) by **48**. The error could be ours. No specialist has reviewed our work, and we have not contacted the authors.

The difference occurs in the subtotal for parents of order 576. Our [865 parent counts](results/2304/descendants_order_576.csv) sum to 1,980,985, compared with 1,980,937 in the paper. The [GAP witness archive](programme/2304/witnesses_2304.zip) tests lower bounds of 131,672 for parent 8582 and 110,320 for parent 8589. These exceed the corresponding published entries by 8 and 28. The witness test gives no upper bound and cannot establish the total difference. The remaining 12 are the difference between the two residual sums over 860 parents each. The published data do not identify their allocation. See the [verification instructions](programme/README.md).

## Recomputing the other orders

A full rerun of the original enumerations for the other orders would need additional code, input lists and intermediate data that are not included here. The [program guide](programme/README.md) explains what can be repeated.
