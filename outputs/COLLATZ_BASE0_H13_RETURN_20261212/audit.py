"""Reconstruct both input pairs from K and check the direct labelled cuts."""
from pathlib import Path
import hashlib

root = Path(__file__).resolve().parent
for line in (root / "SHA256SUMS").read_text().splitlines():
    digest, filename = line.split("  ", 1)
    if Path(filename).name != filename or hashlib.sha256((root / filename).read_bytes()).hexdigest() != digest:
        raise ValueError(filename)


def require(ok):
    if not ok:
        raise ValueError("inconsistent path")


def reverse(word, label):
    x, m = 213284981, 258280326
    trace = [(x, m)]
    for bit in reversed(word):
        x, m = 2*x, 2*m
        if bit == "O":
            require((x-1) % 3 == m % 3 == 0)
            x, m = (x-1)//3, m//3
        require(m % 2 == 0 and bit == "EO"[x % 2])
        trace.append((x, m))
    require((x, m) == (27*label[0]+20, 27*label[1]))
    return trace[::-1]


orig = reverse("EEEOEEEEOOOEE" + "OEO"*4, (498759676, 603979776))
reverse("OEOEOOEEEOEEOOEE", (236716023, 286654464))
require([x % 27 for x, _ in orig[:14]] == [20,10,5,16,11,19,23,25,26,26,26,26,13,20])
require(all(m % 27 == 0 for _, m in orig[:14]))
for k in range(5):
    factor = 2**(13-3*k) * 9**k
    require(orig[13+3*k] == (27*factor*602-7, 27*factor*729))
    require(factor % (3 if k else 8192) == 0)
for i in (0, 1):
    require(2**16*orig[16][i] == 3**6*orig[0][i]+(103064 if i == 0 else 0))
print("PASS: file hashes, inverse paths and direct cut obstructions.")
