from pathlib import Path
from math import prod
from functools import cache
DAT=Path("work")
def exact(x,y):
    q,r=divmod(x,y)
    assert not r
    return q
def gl(d):
    return prod((1<<d)-(1<<i) for i in range(d))
