"""Integrity, affine replays and optional clean Lean 4.21 build. Python 3.10+."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

root = Path(__file__).resolve().parent
src = root / "lean"
manifest = root / "SHA256SUMS"
modules = {".".join(p.relative_to(src).with_suffix("").parts): p for p in src.rglob("*.lean")}
audits = sorted((root / "audit").rglob("*.lean"))


def require(ok, message):
    if not ok:
        raise SystemExit(message)


def digest(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()


def imports(path):
    for name in re.findall(r"^import[ \t]+([\w.]+)", path.read_text(), re.M):
        if name.split(".")[0] not in {"Lean", "Std", "Init", "Mathlib", "Batteries"}:
            require(name in modules, f"Missing {name} in {path}")
            yield name


def ordered(names):
    order, visiting = {}, set()

    def visit(name):
        if name in order:
            return
        require(name not in visiting, f"Import cycle at {name}")
        visiting.add(name)
        for dep in imports(modules[name]):
            visit(dep)
        visiting.remove(name)
        order[name] = modules[name]

    for name in sorted(names):
        visit(name)
    return order


def check():
    expected = {}
    for line in manifest.read_text().splitlines():
        h, name = line.split("  ", 1)
        p = root / name
        require(root in p.resolve().parents and p.is_file() and not p.is_symlink(), name)
        require(p not in expected and digest(p) == h, f"Integrity failure {name}")
        expected[p] = h
    for p in [*modules.values(), *audits, *(root / "checks").glob("*.*"), Path(__file__).resolve()]:
        require(p in expected, f"Unlisted input {p}")
    for path in audits:
        list(imports(path))
    for receipt in json.loads((root / "receipts/summary.json").read_text()).values():
        for name, h in receipt["source"].items():
            require(any(p.name == name and x == h for p, x in expected.items()), name)
    for path in (root / "receipts").glob("RECIBO*.txt"):
        text = path.read_text()
        require("Independent import exit 0" in text, path)
        for h, name in re.findall(r"^([a-f0-9]{64})  (\w+\.lean)$", text, re.M):
            require(any(p.name == name and x == h for p, x in expected.items()), name)
    print(f"{len(expected)} hashes, {len(ordered(modules))} modules, {len(audits)} audit inputs", flush=True)
    for p in sorted((root / "checks").glob("*.py")):
        subprocess.run([sys.executable, "-I", "-B", str(p)], cwd=p.parent, check=True)


def rebuild(all_sources):
    import_roots = {n for a in audits for n in imports(a)}
    plan = ordered(modules if all_sources else import_roots)
    version = subprocess.check_output(["lean", "--version"], text=True)
    require("version 4.21.0," in version, version)
    with tempfile.TemporaryDirectory() as work:
        env = os.environ.copy()
        env["LEAN_PATH"] = os.pathsep.join([work, env.get("LEAN_PATH", "")])
        lean = ["lean", "-j1", "-s65536", "-DElab.async=false"]
        for name, p in plan.items():
            obj = Path(work) / p.relative_to(src).with_suffix(".olean")
            obj.parent.mkdir(parents=True, exist_ok=True)
            print(name, flush=True)
            subprocess.run([*lean, "-o", str(obj), str(p.relative_to(src))],
                           cwd=src, env=env, check=True)
        for path in audits:
            log = subprocess.check_output([*lean, path.name], cwd=path.parent, env=env, text=True)
            print(log)
            reports = re.findall(r"depends on axioms:\s*\[([^]]*)\]", log)
            for report in reports:
                require({x.strip() for x in report.split(",")} <=
                        {"propext", "Classical.choice", "Quot.sound"}, report)
            require(reports or "does not depend on any axioms" in log, path)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--lean", action="store_true", help="rebuild dependency closure and run audits")
    parser.add_argument("--all", action="store_true", help="rebuild all bundled modules and run audits")
    args = parser.parse_args()
    check()
    if args.lean or args.all:
        rebuild(args.all)
