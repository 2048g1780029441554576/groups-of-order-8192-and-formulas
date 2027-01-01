# Counting groups of order 8192 from source

This directory contains an offline computation of the number of isomorphism
classes of groups of order 2^13. It computes a count for each surviving profile
of the lower exponent-2 central series, including zero counts. The target vector
and its sum are not inputs.

## Requirements

Use a native x86-64 Linux machine with Landlock enabled and BMI2 (PEXT and
PDEP), a C++20 GNU
compiler with OpenMP and unsigned 128-bit integers, Python 3.10 or later
(standard library), GNU time installed at `/usr/bin/time`, and GAP with SmallGrp.
The run was tested with GCC 15, Python 3.14, GAP 4.15.1 and SmallGrp 1.5.4
including its data for order 512. Use that SmallGrp release. The decoder reads
the library's order-512 format and its catalogue intervals. Other library
versions may need a different decoder. GAP also computes conjugacy classes in
permutation groups. Neither the standard run nor the `--cross` run needs a
patched GAP package, ANUPQ, Lean, archived group lists, a network service
or existing binaries from this project. The separate descendant-tree
check has extra requirements described below.

Unpack onto a writable filesystem permitting execution. Allow 2 GiB of free
disk space. Keep the sources and the check table together. In a terminal in
this directory run

```sh
python3 run.py --threads 20 --ram 11
```

If GAP is outside PATH, set the environment variable GAP to the path of its
executable. The executable must accept standard GAP options and a file name.
For example, with four workers and a smaller memory budget use

```sh
GAP=/opt/gap/bin/gap python3 run.py -j 4 --ram 6
```

Compilation uses `-march=native`. Keep assertions enabled in C++ and Python.
The thread limit includes concurrent jobs and threads per OpenMP team.
The memory option is a scheduling budget in GiB (minimum 3 for a full run,
2 for calibration alone). The scheduler
reserves estimated peak memory per active job. It does not impose a kernel
memory limit. Leave memory for the operating system. Smaller budgets and
thread counts reduce concurrency. Options are listed by `python3 run.py -h`.

## Temporary files and failure handling

The driver checks the fraction of allocated inodes on `/tmp` using
`statvfs`. Check with `df -i /tmp` before starting. The computation stops
if more than half are in use. The main scheduler checks at least once
per second while waiting for jobs. GAP has a separate quarter-second
watchdog. It runs with standard input from `/dev/null`, quits on errors,
and has a limit of 2700 seconds per invocation (900 for the optional
descendant check). Each GAP invocation has a fresh private directory.
Landlock restricts creation of filesystem objects to that directory.
The driver pre-creates the one raw catalogue file that GAP has to open
outside it. Failure to enable the restriction aborts the job.

Some versions of GAP retry a failed `TmpName()` indefinitely inside
`Process`. The start scripts load `src/private.g` first to return a fresh
name in a private directory or stop on failure. The watchdog also stops
jobs that accumulate excessive diagnostics or more than 512 temporary
entries. Always start the scripts through the Python drivers.

## Checkpoints and output

* `python3 run.py --check-only` stops after recalculating the small orders.
  A normal run performs the same calibration before starting any count at
  order 8192. Independent input generators may run during calibration.
* Reissue the same command after an interruption. Completed jobs have JSON
  records in `done/`. The driver checks source and input digests before using
  them. Large enumerations also keep parent or interval journals in `work/`.
  Some shorter generators restart from the beginning. Keep all four generated
  directories together and use one invocation per directory. To recompute
  from scratch, unpack a fresh copy. Do the same after changing the sources,
  libraries or machine architecture.
* `calibration.csv` lists the smaller profiles, computed values and methods.
  `profiles.csv` contains the target profiles in increasing class and then
  lexicographic order. Each row has three semicolon-separated fields,
  `profile;count;methods`. Commas separate layer dimensions or methods.
  `total.txt` is the integer sum of the 309 rows. Use arbitrary precision when
  reading the counts. A spreadsheet can silently round large integers.
* Individual job output, diagnostics and resource usage are in `log/`. Each
  successful `.time` file gives user CPU seconds, system CPU seconds, elapsed
  seconds and peak resident memory in KiB. Timings on a resumed job describe
  the last invocation. A nonzero exit indicates failure. Consult the indicated
  error file before continuing. For GAP, the driver additionally checks an
  end marker and the class sizes.

## Inputs and coverage

The single supplied number table, `checks.csv`, consists of all 484 candidate
profiles at exponents 1 to 12 with their reference counts. These are regression
tests from earlier enumerations of orders up to 1024, 2048 and 4096. They
are never used to fill a row at exponent 13. The program regenerates the
profile set, module types, matrix classes, parent quadratic maps, stabilizers,
column orbits, extension spaces and large parent streams. The mathematical
exclusion rules and classification lemmas in the enumeration are assumptions
of the computational check. Agreement with the smaller orders is a test of
their implementation.

For a group G, put P(1) = G and P(i+1) = P(i)^2 [P(i),G]. The profile records
the dimensions of the successive elementary abelian quotients over F2.
The code in `src/profiles.py` enumerates all compositions and applies ten
necessary conditions. The assignment in `src/plan.py` uses dimensions only.
A class-two quotient has a space E of e independent quadratic forms on the
first layer of dimension d. Its stabilizer acts on the space of admissible
new relations. Taking the quotient by the last nonzero layer is canonical,
so contributions from inequivalent parents are disjoint.

| Method in the output | Main calculation |
|---|---|
| base | The elementary abelian case, invariant subspaces in the space of quadratic forms, and cyclic Frattini subgroups. The last two use two formulas each. |
| one, two | Rank moments for a final line, or two quadratic forms on a small support with an incidence check. |
| graph | Fixed points in the extension module, with a separate dual-space enumeration for dimension four and large e. |
| joint | Compatible pairs of coupling rows and invariant superspaces, with an injectivity sieve. |
| stream3, stream4 | Process class-two parents in blocks. Use the extension module for the third layer or stable flags and lifts for the fourth. |
| four, inc, carrier | Graded pairs and affine lifts. The last two enumerate the nonzero top coupling before the remaining subspace. |
| pc, fast | Collect power and commutator relations by increasing weight difference. The fast version also reduces stabilizer orbits. |
| symbolic, bridge | Count simultaneous Boolean solutions of consistency and automorphism equations. The bridge obtains the frames from a dedicated five-layer search. |
| sym, nine, axis, wide | For final runs of ones, add the cyclic contribution and the contribution with vanishing leading square, using a symplectic or axis calculation. The wide versions use larger masks. |
| eight | Four-layer lifts above two quadratic forms with the action split along the support. |
| words | Optional four-layer word calculation with simultaneous lifts. |

For exponent at most eight, `src/parents/klein.g` constructs class-two maps
from SmallGroup presentations. For exponent nine, `daten.g` uses
ReadSmallLib to extract the 106 blocks. The C++ decoder keeps parents with
at least two independent admissible rows, as required by the routes using
this catalogue. Larger parents are constructed by extending hyperplanes
and solving full-support incidence problems. Equivalent candidates are
removed by an exact isomorphism test. For a space T of admissible rows,
the number of ordered independent pairs in T is
(2^dim(T) − 1)(2^dim(T) − 2). Summing this weight times the orbit size
over the parent list gives the same mass as the column enumeration.
The axis lists instead use the number of marked axes. For stabilizers
larger than 192 the driver normally passes generators to GAP, verifies
the group order, and weights representatives by their conjugacy class
sizes. A separate direct enumeration supplies the full matrices for the
dual-space route. Orbit averages and final counts use integer arithmetic.

## Additional comparisons

Use the following command either in a fresh directory or in the directory
of a completed standard run. Reissuing it reuses completed jobs and checks
that each additional answer agrees with the primary answer before writing
the sum. No profile is added twice.

```sh
python3 run.py -j 20 --ram 11 --cross
```

The standard run already compares two formulas for all nine class-two
profiles and the eleven longer profiles whose second layer has dimension
one. The elementary abelian case is unique. The extra option adds

* simultaneous Boolean equations for 77 profiles of rank two with second
  layer of dimension at least two and class four through eight. The main
  computation for these profiles lifts one weight difference at a time.
* word collection for 28 four-layer profiles. The list is in
  `src/solve.py`. The two four-layer methods share a parent catalogue but
  use different equations for the lifts. In particular, for (7,3,2,1)
  the stabilizer of the first parent has order 61436067840. Both methods
  use conjugacy class weights to avoid constructing all its elements.

The two options thus exercise different methods for 125 of the 309 rows.
Some methods share algebraic reductions and input generators. Agreement
does not amount to a separate proof of those shared parts. The scope of
the extra option is bounded by the cost of the Boolean systems and by
the size of the word solver's elimination arrays. In particular, the
word solver requires at most 48 rows in one of its matrices. It is not
used for (7,2,2,2).

### Optional descendant trees

This check uses GAP, SmallGrp, AutPGrp and a configured **ANUPQ 3.4.0**
source directory with `include/config.h`, `Makefile.am` and `src/`. Install
the matching ANUPQ 3.4.0 package in GAP, GNU patch, GCC and GMP development
files. A pseudo-terminal must be available to GAP for communicating with
the child process. Set `ANUPQ_SRC` to the root of the configured sources.
For example,

```sh
ANUPQ_SRC=/opt/gap/pkg/anupq python3 optional/descendants.py -j 2
```

The Python driver copies the requisite C sources to a fresh subdirectory
of `pq/`, applies `optional/count.patch`, and builds a private executable.
It leaves GAP and the installed package unchanged. The patch counts orbits
of descendants at the final level, records the number of children and
the number that can have children for each class, and keeps scratch files
in the private working directory. When the last step has size one, the
fast path counts orbits of hyperplanes supplementing the nucleus by
joining the nonzero dual vectors under the automorphism generators.

For initial dimensions (2,2), (2,3) and (3,2) the program finds every
class-two root in SmallGrp, then uses the remaining layer dimensions as
step sizes. Taking a quotient by the last layer recovers a unique parent
up to isomorphism. Consequently the descendant trees are disjoint.
The driver checks the number of roots and all 160 applicable smaller
profiles of class at least three. It computes 112 target rows of class at
least four in `pq/extra.csv`. The latter include the 77 rank-two profiles
tested by the simultaneous equations. Use `--check-only` for calibration.
Rerun the same command to reuse completed batches. Use a fresh directory
after changing the compiler, source installation or libraries.

### Optional class-three check for a final line

For the seven profiles (d,e,1) with e at least two, a second program
uses a sum over extensions of the space of quadratic forms. It shares
the rational canonical classes with the primary rank calculation.
It needs Clang with 256-bit integers and the corresponding bit-counting
builtins. It was tested with clang++-21. If the compiler has a different
name, set the environment variable `CXX_LINES`.

```sh
python3 lines/run.py -j 3 --ram 2
```

This driver generates its own matrix classes. It recalculates the 28
smaller profiles in scope and writes `line-check/test.csv` before running
the seven target profiles and writing `line-check/extra.csv`. The same
command resumes completed profiles. Use `--check-only` for calibration.

### Inspecting the coverage

The two separate checks above may be run independently. When a main
result exists they also compare their answers with it. To see the
coverage from all completed computations in this directory, run

```sh
python3 coverage.py
```

This verifies the sum and compares any extra tables with the main result.
It writes `coverage.csv`, spelling out the two formulas inside each
nontrivial base case. An empty last column denotes a profile with no
further calculation in this run.

## Measured run and scope

The full run started with an empty working directory populated only with
the source package. Read access to the project, reference vector and any
old intermediate files was denied. On an AMD Ryzen 9 7945HX, with other
work on the same machine, the main command was

```sh
python3 run.py -j 20 --ram 11 --cross
```

All **309** profile values, including **38** zeros, agreed with the two
reference tables checked outside the computation. Their sum was
**28,879,247,138,101,957,041,153,318,843**. The driver generated 414 counts for
these 309 rows and checked agreement before summing. The two formulas
inside a base case are counted as one driver result.

| Measurement | Workers | Elapsed seconds |
|---|---:|---:|
| Full run with compilation, input generation, calibration and `--cross` | 20 | 3512.39 |
| Calibration checkpoint within that run, 484 profiles and 814 method checks | 20 | 294.8 |
| Restart of that completed run, using all checkpoints | 3 | 1.70 |
| Separate standard calibration from scratch, 647 method checks | 3 | 875.72 |
| Optional descendant calibration with compilation | 2 | 115.24 |
| Optional 112 descendant counts after calibration | 2 | 271.93 |
| Optional final-line calibration with compilation | 3 | 13.60 |
| Optional seven final-line counts after calibration | 3 | 850.71 |

The full run used approximately 51547 CPU seconds in total and left
834 MiB of working files. Its largest single-process resident set was
2158016 KiB for (4,4,2,1,1,1). This is a per-process figure. Peak
aggregate RAM was not measured. The distributed scheduler reserves
2560 MiB for that job after the measurement and enforces a 3 GiB minimum
for full runs. The measured run reserved 1150 MiB for this one job.
All other reservations, commands, dependencies and counting kernels
are unchanged. The final settings were checked by repeating the standard
calibration and this job in a fresh directory. Its 2744 parent contributions
were identical. Different GAP class representatives can give different
timings and memory use. A restart of the completed full run reproduced
the calibration, profile table and sum byte for byte.

Both optional programs were run separately in empty source copies and
compared row by row with the main result. Together with `--cross` and
the internal formula comparisons, **167** profiles have more than one
calculation (90 have two and 77 have three). **142** have only one,
including the unique elementary abelian case. In particular, both large
four-layer parent streams, (5,5,2,1) and (6,4,2,1), have a single counting
method. The separate mass and interval checks for those streams check
completeness and bookkeeping. They do not provide another group count.
The file `coverage.csv` identifies the individual rows.
