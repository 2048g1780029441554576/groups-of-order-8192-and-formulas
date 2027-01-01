# Computing and checking the numbers

Run commands from the repository root. The Python scripts need Python 3.10 or later and its standard library. Use ordinary Python with assertions enabled. The examples use `-B` to avoid writing bytecode. The scripts use integers and exact fractions. Primality tests and factorisation use trial division, so very large arguments can be slow.

## Evaluate a formula

| Command | How to read the output |
|---|---|
| `python3 -B programme/count.py 8192` | Adds the 309 rows of [profiles.csv](../results/8192/profiles.csv). |
| `python3 -B programme/count.py 2304` | Sums the rows for one order in [quotients.csv](../results/quotients.csv). The same command accepts 4608, 6400, 6912, 7680, 8748 and 9216. |
| `python3 -B programme/count.py 2nm 6 15` | Returns 11,287 solvable and 107 nonsolvable types. The parameters are n and m. |
| `python3 -B programme/count.py 2nm 9 15` | Returns the two parts of the count for 7680, also tabulated by quotient. |
| `python3 -B programme/count.py 2np2 10 7` | Returns the base value B and the correction R for n and p. |
| `python3 -B programme/count.py 3np 9 13` | Adds the normal and nonnormal contributions for n and p. |

In the prime families, normality refers to the Sylow p-subgroup. In [formel.py](hoelder/formel.py), `summanden(n, m)` yields individual blocks of the squarefree formula and `teile(n, m)` returns the two totals. Work can grow exponentially with the number of prime factors.

## Check the data

```sh
sha256sum -c SHA256SUMS
python3 -B programme/check.py
python3 -B programme/two_layers/check.py
```

The first command checks file integrity. The second runs the table checks below. The third performs additional orbit counts and took about a minute in a single-worker test. For a small trial add `--binary 8 --ternary 5` to the third command.

The files in [results](../results) use UTF-8 and semicolon separators except for the original comma-separated parent list described below. `Anzahl` is the count, `Profil` the list of layer dimensions and `Weg` the method. A status of `vorläufig` records a single source and `bestätigt` a comparison at the indicated level. Each status reflects the stage at which its file was written. A comparison of sums need not verify each input separately.

### Orders 2304 and 4608

The [order checker](orders.py) runs as part of `check.py`. To check just the seven individual orders, run `python3 -B programme/orders.py`. It reads the [tables for both orders](../results/2304). The column `Typ` gives the SmallGrp identifier of the quotient by the 2-core. The column `C` gives the order of the centraliser of the core in a Sylow 3-subgroup. It equals nine in the normal case.

* `frames.csv` groups normal-case counts by Sylow 2-subgroup profile. The checker sums them into the 11 rows of quotient counts in `normal.csv` at each level. The construction in `actions.csv` uses core profiles. At order 2304 its 168 rows agree with `catalogue2304.csv`. At 4608 the construction covers six quotient types. The other five use the known smaller counts explained in Section 4.2.
* `fixed.csv` and `extensions.csv` record nonnormal cases by quotient, core profile, fixed dimensions and centraliser order. At 2304 the direct count in `direct.csv` gives a third comparison, with contributions in `je_L.csv` and, for the nontrivial targets, `je_M.csv`. The smaller comparisons use `catalogue.csv` through order 1152.
* The checker reconstructs `fclasses.csv` from the profiles and compares the nonnilpotent subtotal at parent order 576 with `parents.csv`. For the normal case it checks the 717 parent indices against `independent.csv` after excluding nilpotent groups. The [original list](../results/2304/descendants_order_576.csv) gives one count per parent. Skip its descriptive first line, which contains a comma inside the group notation. The remaining 865 lines each contain two comma-separated integers.

### Witness test for order 2304

The Python checks read every row in the [ZIP](2304/witnesses_2304.zip), check the character masks and count the input rows and pairs. GAP constructs the groups, checks the parents and tests distinctness. Extract the archive in an empty directory, start GAP there with SmallGrp available and run

```gap
Read("zeugen.g");
CheckWitnesses("witnesses.txt");
```

Use GAP 4.15.1 and SmallGrp 1.5.4 for the catalogue numbering and ordered generators used here. The full check constructs 241,992 groups and can take a long time. Wait for `Verified lower bounds` with the pairs `[8582,131672]` and `[8589,110320]`. The archive contains its own explanation of the algorithm. These lower bounds concern only two parents. The difference of 48 in the total remains unresolved.

### Five orders with a fixed coprime factor

In the [fixed-factor tables](../results/fixed), `H` is the quotient identifier, `|N|` the order of the core and `Profil von N` its layer dimensions. Method A builds layers. Method B starts from a full core or Sylow subgroup. The checker compares B with 1,135 catalogue entries and A with B on 1,606 larger profile counts, including the calibration orders 2916, 3200, 3456 and 3840. The order 108 occurs in two families with different cores.

For 7680, four starred rows in A give the normal Hall contributions for quotients of orders 15 and 30. The remaining rows there count nontrivial Hall actions. The checker compares all ten sums with `B7680.csv` and uses the squarefree formula to check the solvability split.

For 9216, six starred rows in A give normal contributions. For the other five quotients, subtract the nonnormal values in `A9216_nonnormal.csv` from the combined profile counts. Missing entries in that file contribute zero. In `B9216.csv`, `Bezug` identifies the group whose profile is recorded. The checker reconstructs `totals9216.csv` by summing B for each value of `|K|`. It compares A with B by quotient and normality, and matches 186 individual nonnormal core counts outside the two exceptional quotients. The paper describes further comparisons that require additional inputs.

### Order 8192

[The two original counts](../results/8192) are labelled N and Z. The checker enumerates all compositions of 13, applies the ten exclusion tests and matches both counts and method descriptions to the profile table. N retains its status before comparison. The N, Z and V codes lead to the method keys and comparison groups in the paper.

The separate [two-layer check](two_layers/check.py) runs the spectral count and the socle embedding count on 46 smaller profiles before the nine profiles at order 8192. Both count invariant subspaces in a space of quadratic forms. They compute the fixed counts differently. Rebuilding the higher layers would also need the full enumeration programs, parent and stabiliser lists, and auxiliary data.

### Odd squarefree part

The [tables for 2ⁿ·m](../results/2nm) give the integer coefficients in `W.csv` and rational weights in `Mittel.csv`. The checker reconstructs W from the weights by counting injections. It also converts the second computation's orbit counts and weights in `BahnenB.csv` and `GewichteB.csv` separately. It checks all 1,624 catalogue orders and two further project values in `Eichung.csv` and reconstructs the 58 nontrivial solvable quotients in `Quotienten.csv`. The short commands in the paper assume the working directory is [hoelder](hoelder).

### Prime square

For [2ⁿ·p²](../results/2np2), use the valuations of p − 1 and p + 1 capped at n as the key in `B.csv`. Add the correction at (n,p) in `R.csv`, taking zero if absent. The files with suffix `_j` split each contribution by image order. The checker reconstructs B from target counts and multiplicities and checks every odd residue using the congruence coefficients. A zero in `Rest` represents residue one. Type J contributes to I. The raw status of each source row is retained. The R check sums the supplied terms and tests which primes can contribute.

`Eichung.csv` covers 45 catalogue orders through 2000 and five larger project values. `Vergleich.csv` contains all 131 rows of the external comparison. Blank fields mean an incomplete external value. The difference is the formula value minus the reference value. The full external database is outside this package.

### Powers of three

The [3ⁿ·p tables](../results/3np) use p = 0 for normal terms. Include such a term exactly when q divides the input prime minus one. For the other rows include only those for the input prime. The two profile tables A and B agree after summing `refined.csv` over fixed dimensions. A blank fixed profile can indicate aggregated data. The checker reconstructs `Koeffizienten.csv`, the layer subtotals and the corrected profiles at level nine. It compares all 1,017 catalogue keys across 500 orders. The optional two-layer check recomputes the normal terms with q = 1, 3, 9 and the active term for p = 2 using power and alternating forms.

## Optional GAP runs

These commands were tested with GAP 4.15.1, SmallGrp and PrimGrp. Compare the regenerated catalogue rows in their original order on a Linux system.

```bash
set -eo pipefail
gap -q -A --quitonbreak programme/catalogue.g </dev/null | diff -u results/3np/catalogue.csv -
gap -q -A --quitonbreak programme/hoelder/j1.g </dev/null
python3 -B programme/hoelder/suzuki.py gap
gap -q -A --quitonbreak programme/hoelder/raeume.g </dev/null
```

The final three commands check selected calculations concerning J₁, Sz(8) and the two actions on invariant 3-spaces. The last line should give 43 and 45 orbits. Full group catalogues, original intermediate files and complete enumeration code for all cases are outside this distribution.
