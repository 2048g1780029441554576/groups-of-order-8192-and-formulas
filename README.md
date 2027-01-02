# Counting groups of order 8192, formulas and further orders

There are **28,879,247,138,101,957,041,153,318,843** groups of order **8192** = 2¹³, up to isomorphism. This is a computed result with a written proof. It is **not** verified in Lean.

**Three related projects:** [Order 2048, with Lean proof](https://github.com/2048g1780029441554576/groups-of-order-2048) · [Orders 2ⁿ·p and 4096](https://github.com/2048g1780029441554576/groups-of-order-2n-p) · **Order 8192, formulas and further orders** (this one)

**How this was made:** The proofs, programs and texts were produced almost entirely by AI systems under human direction. No mathematician has reviewed them yet. Please treat the results as claims to be checked.

## Start here

| | English | Deutsch |
|---|---|---|
| **Overview:** results, main ideas, where to find each proof | [Methods and guide](docs/en/Methods_and_guide_to_the_proofs_EN.pdf) (18 pages) | [Methoden und Wegweiser](docs/de/Methoden_und_Wegweiser_zu_den_Beweisen_DE.pdf) (19 Seiten) |
| **Compute g(8192) yourself** on Windows or Linux, about half an hour with 20 threads | [`computation/`](computation) | [`computation/`](computation): g(8192) selbst berechnen (Anleitung auf Englisch) |
| **What was checked, and what was not** | [`CHECKS.md`](CHECKS.md) | [`CHECKS.md`](CHECKS.md): was geprüft wurde und was nicht (auf Englisch) |
| **What does a typical group look like?** | [Comparison with a 2026 preprint](docs/en/Typical_groups.md) | [Vergleich mit einem Vorabdruck](docs/de/Typische_Gruppen.md) |

## Results

`g(N)` is the number of groups of order `N` up to isomorphism.

| Order | Number of groups | Written proof |
|---:|---:|---|
| **8192** = 2¹³ | **28,879,247,138,101,957,041,153,318,843** | [English](docs/en/Proof_Groups_8192_EN.pdf), [Deutsch](docs/de/Beweis_Gruppen_8192_DE.pdf) |
| 2304 = 2⁸·3² | 15,756,178 (**differs from the literature**, see below) | [English](docs/en/Proof_Groups_4608_EN.pdf), [Deutsch](docs/de/Beweis_Gruppen_4608_DE.pdf) |
| 4608 = 2⁹·3² | 9,880,287,690 | same paper |
| 6400 = 2⁸·5² | 16,321,501 | [English](docs/en/Proof_Groups_allg_EN.pdf), [Deutsch](docs/de/Beweis_Gruppen_allg_DE.pdf) |
| 6912 = 2⁸·3³ | 195,304,244 | same paper |
| 7680 = 2⁹·3·5 | 18,517,111,304 | same paper |
| 8748 = 2²·3⁷ | 177,044 | same paper |
| 9216 = 2¹⁰·3² | 109,103,274,336,956 | same paper |

**Whole families of orders**

| Orders | Valid for | Example | Written proof |
|---|---|---|---|
| 2ⁿ·m | n ≤ 9, m odd and squarefree | g(7680) = 18,517,111,304 | [English](docs/en/Proof_Groups_2nm_EN.pdf), [Deutsch](docs/de/Beweis_Gruppen_2nm_DE.pdf) |
| 2ⁿ·p² | n ≤ 11, p an odd prime | g(50,176) = 109,103,060,440,721 | [English](docs/en/Proof_Groups_Formula_EN.pdf), [Deutsch](docs/de/Beweis_Gruppen_Formel_DE.pdf) |
| 3ⁿ·p | n ≤ 9, p a prime other than 3 | g(255,879) = 1,959,283,461,328 | [English](docs/en/Proof_Groups_3_to_n_times_p_EN.pdf), [Deutsch](docs/de/Beweis_Gruppen_3hoch_n_mal_p_DE.pdf) |

The summation formula for 2ⁿ·m holds for every n. The number tables stop at n = 9.

## Two differences from published numbers

**Order 49,928 = 8·79².** We get **42**, the table at [groups.quendi.de](https://groups.quendi.de) gives **41** (copy of 30 December 2026). This one is easy to check. The same table gives 42 for 8·p² with p = 23, 31, 47 and 71, the other primes up to 79 that are 7 modulo 8 (p = 7 is a special case with two more groups). Our count depends only on that remainder. A count by hand takes one page, see Section 2 of the [paper on 2ⁿ·p²](docs/en/Proof_Groups_Formula_EN.pdf).

**Order 2304.** We get **15,756,178**, which is 48 more than in [arXiv:1306.4239v2, Section 6.1](https://arxiv.org/abs/1306.4239v2). The error could be ours. [Details](CHECKS.md#order-2304) show where the difference arises and how to test part of it in GAP.

**Found an error or have a question?** Please open an [issue](https://github.com/2048g1780029441554576/groups-of-order-8192-and-formulas/issues). Short hints are welcome, too.

## Use the numbers

With Python 3.10 or later, no other software:

```sh
python3 -B programme/count.py 8192          # one order
python3 -B programme/count.py 2nm 9 15      # 2^9 * 15 = 7680
python3 -B programme/count.py 2np2 10 7     # 2^10 * 7^2
python3 -B programme/count.py 3np 9 13      # 3^9 * 13
python3 -B programme/check.py               # check the tables
```

These commands add up stored tables. To compute g(8192) from nothing, use [`computation/`](computation).

| Folder | Contents |
|---|---|
| [`docs/`](docs) | All papers in English and German |
| [`computation/`](computation) | Program for g(8192), needs only Python and a C++ compiler |
| [`8192-recompute/`](8192-recompute) | Earlier program for g(8192), uses GAP with the SmallGroups library, kept for comparison |
| [`results/`](results) | All tables |
| [`programme/`](programme) | Programs for the tables, with a [guide](programme/README.md) |
| [`lean/`](lean) | Lean proof of the general formula for 2ⁿ·m and of g(48) = 52, with a [guide](lean/README.md). The large numbers are not proved in Lean. |

`sha256sum -c SHA256SUMS` checks that all files are intact.

[Apache License 2.0](LICENSE)
