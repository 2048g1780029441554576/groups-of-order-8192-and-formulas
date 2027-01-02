# How the program works

For a 2-group G let P₁ = G and Pᵢ₊₁ = Pᵢ²[Pᵢ,G]. The quotients Pᵢ/Pᵢ₊₁ are elementary
abelian. Their dimensions form the *profile* of G, a composition of n for |G| = 2ⁿ. The
program counts the isomorphism classes for each profile. It relies on the profile bounds in
`src/profiles.py` and on the classification and lifting theorems in the
[written proofs](../docs/en). The choice of methods in `src/plan.py` and the sizes of the bit
fields are made for n ≤ 13.

1. **Two layers.** The quadrics of the second layer span an e-dimensional subspace E of
   Sym²(V*) with dim V = d, and GL(V) acts on these subspaces. The number of orbits is
   computed by two module formulas. For e = 1, longer chains are also treated by two formulas.
2. **Parents.** `src/free/orbits.cpp` describes E by its intersection with the squares, its
   image under polarisation and a linear section. The stabiliser of the first two acts on the
   sections by affine maps. Before filtering, the orbit lengths must add up to the Gaussian
   coefficient. `src/catalogue.py` checks these masses, the identifiers, the number of
   parents and the class weights again.
3. **Conjugacy classes.** `src/cc/classes.cpp` splits off the common radical of the quadratic
   map. With fixed diagonal blocks A and B, the lower block remains modulo the image of
   Y ↦ YA + BY. The class weights must add up to the order of the stabiliser.
4. **Large parent lists.** The programs in `src/pc` generate only the spaces that can occur in
   the extension at hand, via hyperplanes and full supports or via marked axes. A
   count of pairs from the column computation must agree with the sum over all orbits.
5. **Higher layers.** The quotients by the terms of the series are characteristic, so the
   contributions of different parents are disjoint. Higher layers are counted by averaging
   over invariant subspaces and over lifts of the power and commutator relations.
6. **Calibration.** `checks.csv` is read only after the smaller orders have been counted. Every
   row and every registered method must agree. Only then does the counting for order 8192
   start. No value is taken from the table.

## Running and resuming

Each finished job is recorded in `done/` with SHA-256 hashes of its files. A restart checks
these hashes and continues. If it reports a damaged file or changed sources, start with a
fresh copy. Use a fresh copy for an independent run, too. Keep assertions enabled in C++
and Python. The binaries are built with `-march=native` and belong to the machine that
compiled them. The `--ram` value is a planning budget, not a hard limit.

`log/` holds the raw output of every step. The files ending in `.time` give its elapsed time in
seconds. `log/classes.out` and `log/planes.out` hold the mass checks.

The macros `CHECK_COLUMNS` and `CHECK_PRODUCT` compare the accelerated operations with
direct elimination and sorted monomial products. They are off in normal runs.
