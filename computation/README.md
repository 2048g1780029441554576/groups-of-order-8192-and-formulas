# Computing the number of groups of order 8192

This program recomputes the number of groups of order 8192 from scratch. With 20
threads it takes about **half an hour**. It needs only a C++ compiler and Python. It uses
no GAP, no SmallGroups library and no stored intermediate data.

It is a computation, **not a proof**, and the number is not verified in Lean.

## Run it

You need two free programs: **Python 3** (3.10 or newer) and the C++ compiler **g++**.

**Windows** (in PowerShell). Install both once, then open a new window:

```powershell
winget install Python.Python.3.12
winget install BrechtSanders.WinLibs.POSIX.UCRT
```

**Linux** (Ubuntu or Debian):

```sh
sudo apt install python3 g++
```

Then download this repository (green button *Code*, *Download ZIP*), unpack it, open a
terminal in the folder `computation` and type

```sh
python3 run.py -j 8        # on Windows: python run.py -j 8
```

The number after `-j` is the number of threads. With fewer threads it takes
correspondingly longer. You can stop the program and start it again later with the same
command. It continues where it stopped.

**To try it first:** `python3 run.py -j 8 --check-only` counts only the orders 2 to 4096.
That takes a few minutes.

| Option | Meaning |
|---|---|
| `-j 8` | use 8 threads (default 4) |
| `--ram 8` | plan with 8 GiB of memory (default 6, at least 3) |
| `--check-only` | stop after order 4096 |
| `--cross` | count some profiles by further methods as well (slower) |

It needs about 2 GB of free disk space and a 64-bit PC processor from about the last ten
years (Intel or AMD).

## What you get

| File | Content |
|---|---|
| `total.txt` | the number of groups of order 8192 |
| `profiles.csv` | its 309 partial results |
| `calibration.csv` | the partial results for the orders 2 to 4096 |

## Is the result right?

* Before counting order 8192, the program counts the orders 2 to 4096 and compares all 484
  partial results with the known values in `checks.csv`. It stops if one differs.
* `checks.csv` contains no value for order 8192.
* All 309 partial results agree with those of our [earlier program](../8192-recompute),
  which uses GAP and the SmallGroups library.
* The two programs share part of the counting code. They are **not** two fully independent
  computations.

The program was written by AI systems under human direction. No mathematician has
reviewed it. Some comments and names in the code are German.

Technical details for experts: [`METHODS.md`](METHODS.md)
