"""Verify this A11 package against its published dependencies. Python 3.10+."""

import argparse
from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path
import re
import sys


ROOT = Path(__file__).resolve().parent
BASE = "7cbc8fba68a18deed92f082eaa5ebcb7d7254f4b"
CORE = "Base0A11855"
NETWORK = "Base0A11855Network"
PROOF = "Base0A11855Fresh"
FINAL = "CollatzResidualBase0Rank0A11855"
PARENT = "CollatzResidualBase0Rank0A11Cut205"
RANK2 = "Base0Rank2Partial"
PARENT_RECEIPT = "7bdb82da9dc93771b5098a656427a769af85c0bb705ab04a8822b59999950b24"
PROOF_RECEIPT = "212cae621a84b089c2826bb2f04a3f8154a4ed7f5bddec1bb7b4ea4f01aa7e55"
FINAL_RECEIPT = "ebca51f7b75e2a5959b6ebb0eff9359013dfacccc729e1a608aa93fede76a146"
OBJECT = re.compile(r"[a-f0-9]{64}")
DEFINITION = re.compile(r"^def (\w+) \(([jt]) : Nat\) := (\d+\+\d+\*\2)$", re.M)
INHERITED_COUNTS = {"Base0Rank1_128": 228, "Base0Rank1Complete": 54, RANK2: 28}


def load_common(repository):
    from hashlib import sha256

    path = repository / "outputs/COLLATZ_BASE0_RANKS_20261213/verify.py"
    expected = "956089623f0d13ef3ddb64cfb08892cac0c5a67927942656018a94bd1de4ff0f"
    if not path.is_file() or sha256(path.read_bytes()).hexdigest() != expected:
        raise SystemExit("Published common verifier is missing or differs from its pin.")
    sys.dont_write_bytecode = True
    spec = spec_from_file_location("collatz_published_verifier", path)
    common = module_from_spec(spec)
    spec.loader.exec_module(common)
    common.ROOT = ROOT
    return common


def check_dependencies(common, repository):
    envelope = common.read_json("dependencies.json")
    external = set(envelope["external"])
    common.require(envelope["base"] == BASE and external == {"Lean", "Std"}, "Baseline pin.")
    modules, release, parents = {}, set(), {}
    for entry in envelope["sources"]:
        name, origin, relative = (entry[key] for key in ("module", "origin", "path"))
        common.require(name not in modules and origin in {"release", "baseline"}, name)
        if origin == "release":
            common.require(relative == f"lean/{name}.lean", f"Release path: {name}")
            release.add(name)
            parent = ROOT
        else:
            common.require(relative.startswith("outputs/") and Path(relative).name == f"{name}.lean",
                           f"Baseline path: {name}")
            parent = repository
        path = common.checked_path(parent, relative, entry["sha256"])
        parents[name] = set(common.imports(path)) - external
        common.require(parents[name] <= modules.keys(), f"Import order or source missing: {name}")
        modules[name] = path

    reachable, pending = set(), [FINAL]
    while pending:
        name = pending.pop()
        if name not in reachable:
            reachable.add(name)
            pending.extend(parents[name])
    common.require(reachable == modules.keys() and len(modules) == 281, "Import closure.")
    common.require(release == {p.stem for p in (ROOT / "lean").glob("*.lean")} and len(release) == 12,
                   "Release source set.")
    print(f"Import closure: {len(modules)} pinned sources, {len(release)} in this package.")
    return modules, release, external


def check_receipt_links(common, repository, modules, release):
    import json

    prior = repository / "outputs/COLLATZ_A11_443_20261213/receipts.json"
    parent = json.loads(prior.read_text())[PARENT]
    common.require(parent["receipt_sha256"] == PARENT_RECEIPT
                   and parent["audited_object_sha256"] ==
                   "099957fc5d5ae6f75514804345111e5f8bcad48a41af1d62220cb68cea7fca38",
                   "Published cut 205 receipt.")
    receipts = common.read_json("receipts.json")
    common.require(receipts.keys() == {PROOF, FINAL}, "Audit roots.")
    expected = {
        PROOF: (PROOF_RECEIPT, [PARENT_RECEIPT], 538, release - {FINAL}),
        FINAL: (FINAL_RECEIPT, [PARENT_RECEIPT, PROOF_RECEIPT], 560, {FINAL}),
    }
    for root, (pin, upstream, parents, covered) in expected.items():
        receipt = receipts[root]
        common.require(receipt["receipt_sha256"] == pin and receipt["parent_receipts_sha256"] == upstream
                       and receipt["checked_parent_pins"] == parents
                       and receipt["modules"].keys() == covered, f"Receipt links: {root}")
        for name, info in receipt["modules"].items():
            path = common.checked_path(ROOT, info["path"], info["sha256"])
            common.require(path == modules[name] and OBJECT.fullmatch(info["audited_object_sha256"]),
                           f"Receipt source/object pins: {name}")


def definitions(common, source):
    return {name: common.affine(expr, var, {}) for name, var, expr in DEFINITION.findall(source)}


def check_books(common, modules, release):
    new = {}
    for name in sorted(release):
        source = modules[name].read_text()
        defs = definitions(common, source)
        books = {}
        for arm, var, side, start, steps, end, odds, cost, word in common.PATH.findall(source):
            common.require(int(steps) == len(word) and arm not in books, f"Clock or name: {name}.{arm}")
            start = common.from_index(side, common.affine(start, var, defs))
            end = common.affine(end, var, defs)
            book = (*start, *end, word, int(odds), int(cost))
            common.replay(book)
            books[arm] = book
        if books:
            new[name] = books
    common.require({name: len(books) for name, books in new.items()} == {CORE: 4, NETWORK: 18},
                   "New physical arms.")
    for left, right in (("aX", "bX"), ("aY", "bY")):
        common.require(new[CORE][left][2:4] == new[CORE][right][2:4], f"Meeting: {left}, {right}")

    cited = "\n".join(modules[name].read_text() for name in (CORE, NETWORK))
    for name, count in INHERITED_COUNTS.items():
        names = set(re.findall(rf"\b{name}\.(r\w+[LR]\d+)\b", cited))
        books = dict(common.declared_books(modules[name]))
        common.require(len(names) == count and names <= books.keys(), f"Inherited arms: {name}")
        for arm in sorted(names):
            common.replay(books[arm])
        if name == RANK2:
            check_specialization(common, modules[CORE].read_text(), books, names)
    print(f"Physical replay: {sum(map(len, new.values()))} new and {sum(INHERITED_COUNTS.values())} inherited arms.")


def check_specialization(common, source, books, names):
    defs = definitions(common, source)
    used = set()

    def specialize(pair):
        base, slope = pair
        return base + 24 * slope, 36 * slope

    for step in range(14):
        left, right = f"r34L{step}", f"r34R{step}"
        used.update((left, right))
        start_left = ("X", "b") if step == 0 else ("Y", f"u{step-1}")
        start_right = ("Y", "b") if step == 13 else ("X", f"u{step}")
        for arm, (side, index) in ((left, start_left), (right, start_right)):
            book = books[arm]
            start, end = specialize(book[:2]), specialize(book[2:4])
            common.require(start == common.from_index(side, defs[index]), f"Specialized origin: {arm}")
            common.replay((*start, *end, *book[4:]))
        common.require(books[left][2:4] == books[right][2:4], f"Specialized meeting: {step}")
    common.require(used == names, "Specialized rank 2 chain.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repository", type=Path, default=ROOT.parents[1],
                        help="Checkout containing the pinned published dependencies.")
    repository = parser.parse_args().repository.resolve()
    common = load_common(repository)
    common.check_manifest()
    modules, release, external = check_dependencies(common, repository)
    check_receipt_links(common, repository, modules, release)
    common.check_receipts(modules, external)
    check_books(common, modules, release)
    print("PASS")


if __name__ == "__main__":
    main()
