"""Reconcile the 312 base paths and affine lifts in the two Lean leaves with the pinned table."""
import ast
from collections import Counter
from pathlib import Path
import re
from runpy import run_path

root = Path(__file__).resolve().parent
audit = run_path(str(root / "audit_selector.py"))
audit["main"]()
image, price, require = (audit[name] for name in ("image", "price", "require"))
tree = ast.parse((root / "CollatzBase65Selector_20261212.py").read_text())
rows = ast.literal_eval(next(x.value for x in tree.body if isinstance(x, ast.Assign) and x.targets[0].id == "ROWS"))
pattern = re.compile(r'\bPath\s+(\d+)\s+(\d+)\s+(\d+)\s+(\d+)\s+(\d+)\s+"([EO]*)"')
lift = re.compile(r'\bliftAffine\s*\(z\s*:=\s*(\d+)\)')

for folder, branch in (("ODD", "Odd"), ("TWO", "Two")):
    source = (root / f"Base65Selector{branch}.lean").read_text()
    paths = pattern.findall(source)
    factors = lift.findall(source)
    require(len(paths) == len(factors), (branch, len(paths), len(factors)))
    actual = Counter((*map(int, p[:-1]), p[-1], int(z)) for p, z in zip(paths, factors))
    expected = Counter()
    for m, r, a, da, u, du, v, dv, *words in rows:
        if (r % 2 == 1) != (folder == "ODD"):
            continue
        starts = ((3*a+2,3*da), (3*u+2,3*du), (27*u+20,27*du),
                  (3*v+2,3*dv), (27*v+20,27*dv), (27*a+20,27*da))
        for (x, dx), word in zip(starts, words):
            y, dy = image(x, dx, word)
            scale, cost = price(word)
            require(dy == scale*(dx >> len(word)), "nonintegral affine lift")
            expected[(x, len(word), y, word.count("O"), cost, word, dx >> len(word))] += 1
    require(actual == expected, (branch, list((expected-actual).items())[:1], list((actual-expected).items())[:1]))
    print(folder, "PASS", len(paths), "base paths and affine lifts")
