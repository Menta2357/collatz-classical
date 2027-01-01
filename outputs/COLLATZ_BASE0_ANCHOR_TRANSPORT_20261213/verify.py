"""Portable replay of the two anchor certificates. Use Python 3.10+."""
import argparse
from hashlib import sha256
from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path

ROOT = Path(__file__).resolve().parent
parent = ROOT.parent / "COLLATZ_BASE0_CYLINDER45_20261213" / "verify.py"
if sha256(parent.read_bytes()).hexdigest() != "604e5eb204eb97349092ae7160dcc7732c2efa7edc3b6669c56fb208dd81c3b5":
    raise SystemExit("Unexpected version of the parent verifier.")
spec = spec_from_file_location("cylinder45", parent)
base = module_from_spec(spec)
spec.loader.exec_module(base)
base.ROOT = ROOT
require = base.require


def check_anchors():
    first, cross = base.read_json("data/anchors.json")
    require((first["case"], cross["case"]) == ("minus2", "cross163"), "Anchor order")
    D, U, E, V = 2**40, 3**19 * 2**19, 2**71, 3 * 2**63
    t, u, T, v = D-2, U-1107, E-163, V-2
    require(0 < u < 45 + 196608*t and 0 < U < 196608*D, "First index price")
    require(U % (3*8192) == 0 and u % 32 == 13 and (u + 1) % 3 != 0
            and (u + 1) % 8192 != 0 and (81*((u-1)//4) + 25) % 32 == 20,
            "Eligibility of the odd auxiliary")
    require(0 < v < T and 0 < V < E and 256*V == 3*E, "Return direction or price")
    require((v-t) % D == V % D == 0 and v >= t, "Return misses the first class")
    for x, p in ((t,D),(T,E),(v,V)):
        require(0 < 25+110592*x < 45+196608*x and 0 < 110592*p < 196608*p,
                "Price of the original second index")
    lean_files = {p.stem: "".join(p.read_text().split()) for p in (ROOT/"lean").glob("*.lean")}
    require(len(lean_files)==2 and "Base0AnchorM2" in lean_files, "Anchor modules")
    m2 = lean_files.pop("Base0AnchorM2")
    nxt = next(iter(lean_files.values()))
    require(f"deftM2(j:Nat):={t}+{D}*j" in m2 and f"defuM2(j:Nat):={u}+{U}*j" in m2,
            "Anchor coefficients")
    require("theoremanchorTransfer(j:Nat)(small:SmallIH(originalA(tM2j))):Transfer(originalA(tM2j)):=" in m2,
            "Anchor hypothesis")
    require(f"deft163(j:Nat):={T}+{E}*j" in nxt and f"deftarget163(j:Nat):={v}+{V}*j" in nxt,
            "Return coefficients")
    require("theoremcrossTransfer(j:Nat)(small:SmallIH(originalA(t163j))):Transfer(originalA(t163j)):=" in nxt,
            "Return hypothesis")
    require("theorembridge(j:Nat)(target:I(target163j)):I(t163j):=" in nxt, "Return direction")
    for row, labels, src, dest, clocks in [
        (first, "LXSY", (t,D), (u,U), [40,19,38,17]),
        (cross, "LLSS", (T,E), (v,V), [64,56,71,63]),
    ]:
        require(len(row["targets"]) == 2, "Two cuts required")
        for i,(tag,book,k) in enumerate(zip(labels, row["books"], clocks, strict=True)):
            x,p = src if i % 2 == 0 else dest
            require(book[1] == k, "Clock mismatch")
            y,d = row["targets"][i//2]
            base.follow(base.affine(tag,x,p), book, (y,d))
            word,_,odd,cost = book
            lean = m2 if row is first else nxt
            param = (("tM2", "uM2") if row is first else ("t163", "target163"))[i % 2]
            decl = f'Path({tag}({param}j)){k}({y}+{d}*j){odd}{cost}"{word}":=by'
            require(decl in lean, "Word or affine endpoint differs from the Lean statement")
        print(f'{row["case"]}: all four affine paths, both cuts and prices passed.')


def check_audits(modules, external):
    records = base.read_json("receipts.json")
    require(len(records)==2, "Two imports required")
    result = {}
    for module,receipt in records.items():
        require(receipt["lean_version"] == "4.21.0" and receipt["independent_import"]
                and receipt["scope_status"].startswith("PASS"), "Missing Lean attestation")
        for name, hexdigest in receipt["published_files"].items():
            base.checked_path(ROOT, name, hexdigest)
        audit = ROOT / f"audit/Audit{module}.lean"
        require(module in modules and set(base.imports(audit)) <= set(modules) | external,
                "Audit dependency mismatch")
        reported = base.axiom_reports(audit.with_suffix(".txt").read_text())
        require(reported and reported == receipt["axioms"]
                and all(set(ax) <= base.STANDARD for ax in reported.values()),
                "Unexpected axioms or audit record")
        print(f"{module}: {len(reported)} axiom reports")
        result[audit] = reported
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--lean", action="store_true", help="Rebuild the pinned closure and reimport the audits.")
    args = parser.parse_args()
    base.check_manifest()
    modules, external = base.check_dependencies()
    audits = check_audits(modules, external)
    check_anchors()
    if args.lean:
        base.rebuild(modules, audits)
