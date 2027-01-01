# Checking the Lean proofs

The [definition of the count](Gruppen2048/Types.lean) uses group laws on a finite set modulo group isomorphism. The two proof targets share that definition.

* [Hölder formula](Hoelder/Hauptsatz.lean). For every nonnegative n and positive odd squarefree m, `hoelder_groups` expresses g(2ⁿm) as a sum over ordered factorizations dtu = m. The summands are H(t,u) times an orbit count W(n,d,u). The formula with mathematically defined W needs no numerical table. For a supplied table, `hoelder_table` assumes the needed W equalities. [Tabellenform](Hoelder/Tabellenform.lean) gives the analogous interface `hoelder_images` with fixed-image counts. [PruefeHauptsatz](PruefeHauptsatz.lean) checks the types and lists the axioms.
* [Order 48](Summe48.lean). The finite tables and witnesses in the imported modules are checked in Lean. The census proves completeness, validity and separation of the representatives. [Check48](Check48.lean) checks `Mess.groups48 : Gruppen2048.numberOfGroups 48 = 52` and prints its axioms.

## Requirements

Use Lean **4.37.0**, Bash and a built mathlib **v4.37.0** environment. The tested mathlib revision is `b19a33db3379b26e9dd8e640ee93c4f0548fca0a`. The library and its dependencies are external. In particular, the compiled GroupTheory modules for complements, transfer, Schur–Zassenhaus and semidirect products must be available.

From the root of this repository, with `MATHLIB` set to the absolute path of a built mathlib checkout, run

```bash
proofs="$PWD/lean"
(cd "$MATHLIB" && lake env bash "$proofs/check.sh")
```

If `lean` and the matching compiled packages are already on `PATH` and `LEAN_PATH`, respectively, run `bash lean/check.sh` directly.

The script compiles the 65 modules in [dependency order](modules.txt) into a temporary directory, using one Lean worker and treating warnings as errors. It removes its own build products on exit. Allow several minutes and roughly 8 GiB of available memory. All ten printed axiom lists in the tested build contained only `propext`, `Classical.choice` and `Quot.sound`. No local group-enumeration software is needed.
