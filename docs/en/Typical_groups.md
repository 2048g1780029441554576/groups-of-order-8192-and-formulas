# What does a typical group of order 2048, 4096 or 8192 look like?

[Deutsch](../de/Typische_Gruppen.md)

In October 2026 Ning Su and Binzhou Xia posted the preprint
[*Almost all finite groups are 2-groups of class two*](https://arxiv.org/abs/2610.11092).
It gives an approximation for the number of groups of order 2^m that becomes exact in the
limit, and it describes what a typical group looks like when m is very large. Here we
compare this with our exact numbers.

## The number of groups

| Order | Exact number | Number / approximation | Two layers |
|---|---:|---:|---:|
| 2^8 = 256 | 56,092 | 2.030 | 53.623 % |
| 2^9 = 512 | 10,494,213 | 1.669 | 83.720 % |
| 2^10 = 1024 | 49,487,367,289 | 0.961 | 98.618 % |
| 2^11 = 2048 | 1,780,029,441,554,576 | 0.938 | 99.677 % |
| 2^12 = 4096 | 1,058,184,632,723,559,329,137 | 1.196 | 99.963 % |
| 2^13 = 8192 | 28,879,247,138,101,957,041,153,318,843 | 0.973 | 99.999 % |

The approximation is M₂(m) from Theorem 1.2 of the preprint. The value 1 would mean that
both agree. For order 8192 the approximation is about 3 % too large. Order 4096
is still further away, at about 20 %.

*Two layers* means that the lower exponent-2 central series has length two. In the
terms of the preprint, the Frattini subgroup is central and elementary abelian. The
preprint proves that the share of these groups tends to 100 %.

## How many generators are needed?

The number of generators is the smallest number of elements from which the whole group
can be built.

| Order | Generators | Exact share | Limit |
|---|---:|---:|---:|
| 1024 | 5 | 1.51 % | 0.0 % |
| 1024 | 6 | 97.01 % | 100.0 % |
| 1024 | 7 | 1.47 % | 0.0 % |
| 2048 | 6 | 11.62 % | 11.1 % |
| 2048 | 7 | 88.36 % | 88.9 % |
| 4096 | 7 | 80.43 % | 100.0 % |
| 4096 | 8 | 19.55 % | 0.0 % |
| 8192 | 7 | 0.39 % | 0.0 % |
| 8192 | 8 | 99.23 % | 100.0 % |
| 8192 | 9 | 0.38 % | 0.0 % |

*Limit* is the distribution from Theorem 1.4 for the same remainder of m modulo 3. Shares below
0.1 % are left out. For 2048 and 8192 the exact shares are already close to it. For 4096
almost one group in five still needs 8 generators, although this share tends to zero.

## How reliable is this?

* The number for order 2048, with all its partial results, is proved in Lean.
* The numbers for 4096 and 8192 are computed, **not** proved in Lean. The numbers up to
  1024 are known from the literature.
* The agreement is a plausibility check, not a proof. It would not reveal small errors.
* The preprint's theorems say nothing definite about a single order such as 2048. They describe
  the limit.

The partial results for 8192 are in [`results/8192`](../../results/8192). Adding up the
profiles with the same first entry gives the table above. This page was written by an AI system
under human direction.
