# Counting finite groups up to isomorphism

The reported count for order **8192** is **28,879,247,138,101,957,041,153,318,843**. The first paper splits this count into 309 profiles. The other papers cover three families and seven individual orders. Throughout, `g(N)` counts isomorphism classes of groups of order `N`.

**Start here:** *Methods and guide to the proofs* ([English](docs/en/Methods_and_guide_to_the_proofs_EN.pdf), [Deutsch](docs/de/Methoden_und_Wegweiser_zu_den_Beweisen_DE.pdf)) gives an overview of the results, the main ideas and where to find each proof in the three repositories.

**What does a typical group look like?** ([English](docs/en/Typical_groups.md), [Deutsch](docs/de/Typische_Gruppen.md)) Our exact numbers compared with a 2026 preprint on almost all finite groups.

**Review status.** The proofs, programs and texts were produced almost entirely by AI systems under human direction. No mathematician has reviewed them.

## Order 8192 and three families

| Order | Range of the numerical tables | Example | English | Deutsch |
|---|---|---:|---|---|
| 2¹³ | 271 positive profiles and 38 zeros | g(8192) as above | [38 pages](docs/en/Proof_Groups_8192_EN.pdf) | [38 Seiten](docs/de/Beweis_Gruppen_8192_DE.pdf) |
| 2ⁿ·m | 0 ≤ n ≤ 9, m positive, odd and squarefree | g(7680) = 18,517,111,304 | [41 pages](docs/en/Proof_Groups_2nm_EN.pdf) | [41 Seiten](docs/de/Beweis_Gruppen_2nm_DE.pdf) |
| 2ⁿ·p² | 0 ≤ n ≤ 11, p an odd prime | g(50,176) = 109,103,060,440,721 | [35 pages](docs/en/Proof_Groups_Formula_EN.pdf) | [35 Seiten](docs/de/Beweis_Gruppen_Formel_DE.pdf) |
| 3ⁿ·p | 0 ≤ n ≤ 9, p prime and p ≠ 3, including 2 | g(255,879) = 1,959,283,461,328 | [12 pages](docs/en/Proof_Groups_3_to_n_times_p_EN.pdf) | [12 Seiten](docs/de/Beweis_Gruppen_3hoch_n_mal_p_DE.pdf) |

## Seven individual orders

The paper on **2304 and 4608** ([English](docs/en/Proof_Groups_4608_EN.pdf), [Deutsch](docs/de/Beweis_Gruppen_4608_DE.pdf)) separates the groups according to normality of a Sylow 3-subgroup. The paper on **a fixed coprime factor** ([English](docs/en/Proof_Groups_allg_EN.pdf), [Deutsch](docs/de/Beweis_Gruppen_allg_DE.pdf)) treats the other five orders. The [quotient table](results/quotients.csv) gives all 112 contributions.

| Order | Reported count | Level of agreement in the original computations |
|---:|---:|---|
| 2304 | **15,756,178** | Three computations for each part. All 11 normal-case totals and 253 nonnormal keys agree. **A published count differs.** |
| 4608 | 9,880,287,690 | Two independent computations for each part, compared on 11 normal-case totals and 454 nonnormal keys. They share the quotient list, structural results and libraries. |
| 6400 | 16,321,501 | Both methods agree on 245 nonzero quotient and core profile pairs. |
| 6912 | 195,304,244 | Both methods agree on 583 such pairs. |
| 7680 | 18,517,111,304 | All 10 quotient totals agree. Four terms reuse earlier counts. The 200 individual profile rows in method A remain provisional. The nonsolvable subtotal of 99,926 matches the published table used in the paper. |
| 8748 | 177,044 | Both methods agree on 60 nonzero quotient and core profile pairs, giving 25,221 + 31,706 + 120,117. |
| 9216 | 109,103,274,336,956 | All 11 quotient totals and 22 contributions split by normality agree. Some parent data, stabilisers and code are shared. Some individual profiles remain provisional. |

### Open discrepancy at order 2304

Our result exceeds **15,756,130** in [arXiv:1306.4239v2, Section 6.1](https://arxiv.org/abs/1306.4239v2) by **48**. The error could be ours. No specialist has reviewed our work, and we have not contacted the authors.

The difference occurs in the subtotal for parents of order 576. Our [865 parent counts](results/2304/descendants_order_576.csv) sum to 1,980,985, compared with 1,980,937 in the paper. The [GAP witness archive](programme/2304/witnesses_2304.zip) tests lower bounds of 131,672 for parent 8582 and 110,320 for parent 8589. These exceed the corresponding published entries by 8 and 28. The witness test gives no upper bound and cannot establish the total difference. The remaining 12 are the difference between the two residual sums over 860 parents each. The published data do not identify their allocation. See the [verification instructions](programme/README.md).

## What has been checked?

Two independent computations of a step can still have **shared foundations**. For example, the fixed-factor methods use the same decomposition by the largest normal prime-power subgroup and the same small-group catalogues. Agreement cannot rule out errors in those inputs. The prime-square formula also reuses parts of the individual calculations.

- **8192.** Both counts agree for every [profile](results/8192/profiles.csv). For the nine two-layer profiles the included code recomputes the numbers by two methods. Some other comparisons share classifications, parent lists, stabilisers or code. A fully blind comparison was not established.
- **2ⁿ·m.** The two computations agree on all 2,379 fixed-image coefficients and 2,084 rational weights. They share the structural decomposition, classification results, small-group libraries and some earlier computations. The summation formula holds for all n ≥ 0. The supplied numerical tables stop at nine.
- **2ⁿ·p².** Marked extensions and presentations with prescribed generator images give the same base values and corrections. They share some smaller counts and catalogues. Only part of the underlying profile data was compared directly. At order 49,928 the paper obtains **42**, while the external table used for comparison gives **41**. Section 2 gives the hand count.
- **3ⁿ·p.** Both computations agree on 933 profile counts and all 101 coefficients. Some parent data and linear algebra are common to both. The 1,513 finer entries recording fixed dimensions were cross-checked only in part.

**Lean.** The [general Hölder formula](lean/Hoelder/Hauptsatz.lean) is proved. For evaluations with supplied tables the link to those numbers is **only statement-level in Lean**. The required row equalities are hypotheses. The [separate proof of g(48) = 52](lean/Summe48.lean) needs no such hypotheses. The large numerical counts have no Lean proof here.

## Try the tables

From the repository root with Python 3.10 or later, using only the standard library, run

```sh
python3 -B programme/count.py 8192
python3 -B programme/count.py 2304
python3 -B programme/count.py 2nm 9 15
python3 -B programme/count.py 2np2 10 7
python3 -B programme/count.py 3np 9 13
python3 -B programme/check.py
```

The [program guide](programme/README.md) explains the [CSV tables](results), the optional recomputations and the limits of this package. The programs check the tables and repeat selected counting steps. For order 8192, [8192-recompute](8192-recompute/README.md) computes all 309 profile counts from source (about one hour with 20 threads; GAP with SmallGrp). It reproduces the published values; 142 profiles have only one computation route there, and it is not an independent third proof. For the other orders, a full rerun of the original enumerations would require additional code, input lists and intermediate data. The [Lean guide](lean/README.md) describes the separate proof check.

Run `sha256sum -c SHA256SUMS` to check the files in this distribution.

## Related projects

The [groups of order 2048](https://github.com/2048g1780029441554576/groups-of-order-2048) project contains the earlier Lean proof. The [groups of order 2ⁿ·p](https://github.com/2048g1780029441554576/groups-of-order-2n-p) project includes the paper on order 4096 used in the proof for 8192.

[Apache License 2.0](LICENSE)
