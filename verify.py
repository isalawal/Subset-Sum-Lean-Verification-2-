import pathlib, re, subprocess

root = pathlib.Path("proofs").resolve()
done = set()
failed = set()
allowed = {"Mathlib", "Lean", "Init", "Std",
           "Batteries", "Aesop", "Qq"}


import hashlib, json, os, platform, shutil

cache = pathlib.Path(".lean-compiled-cache").resolve()
cache.mkdir(exist_ok=True)

def digest(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()

prefix = hashlib.sha256(
    pathlib.Path(__file__).read_bytes()
    + subprocess.check_output(["lean", "--version"])
    + b"d13f23b723b8a846827a245b89c10fc7d3f11612"
    + platform.machine().encode()
    + os.environ.get("LEAN_PATH", "").encode()
).hexdigest()

def restore_module(p, entry):
    try:
        meta = json.loads((entry / "manifest.json").read_text())
        if p.with_suffix(".olean").name not in meta:
            return False
        for name, checksum in meta.items():
            if pathlib.Path(name).name != name:
                return False
            if not name.startswith(p.stem + ".") or name.endswith(".lean"):
                return False
            if digest(entry / name) != checksum:
                return False
        for name in meta:
            shutil.copy2(entry / name, p.parent / name)
        return True
    except (OSError, ValueError, TypeError):
        return False

def save_module(p, entry):
    shutil.rmtree(entry, ignore_errors=True)
    entry.mkdir(parents=True)
    meta = {}
    for f in p.parent.glob(p.stem + ".*"):
        if f.is_file() and f.suffix != ".lean":
            shutil.copy2(f, entry / f.name)
            meta[f.name] = digest(f)
    assert p.with_suffix(".olean").name in meta
    (entry / "manifest.json").write_text(json.dumps(meta))

def build(m):
    global prefix
    if m in done:
        return
    if m in failed:
        raise RuntimeError("Blocked: "+m)

    p = root/(m.replace(".", "/")+".lean")
    for dep in re.findall(r"^import\s+(\S+)", p.read_text(), re.M):
        if dep.split(".")[0] not in allowed:
            build(dep)

    prefix = hashlib.sha256(
        (prefix + "|" + m + "|" + digest(p)).encode()
    ).hexdigest()
    entry = cache / prefix

    if restore_module(p, entry):
        done.add(m)
        print("REUSED", m, flush=True)
        return

    print("BEGIN", m, flush=True)
    r = subprocess.run([
        "lean", "-j1", "-DElab.async=false",
        "-s", "65536", "-o", str(p.with_suffix(".olean").relative_to(root)), str(p.relative_to(root))
    ], cwd=root)

    if r.returncode:
        failed.add(m)
        raise RuntimeError("FAILED "+m)

    done.add(m)
    save_module(p, entry)
    print("COMPILED", m, flush=True)

for m in ["AliasPacket51", "TableBudget51", "TableRealization51"]:
    try:
        build(m)
    except Exception as e:
        failed.add(m)
        print(e, flush=True)

audit = "import Lean\n"
audit += "".join("import "+m+"\n" for m in sorted(done))
audit += """
open Lean
set_option maxHeartbeats 100000000
run_elab do
  let env ← getEnv
  for mod in MODULES do
    let some i := env.header.moduleNames.findIdx? (fun m => m.toString == mod)
      | throwError "missing module"
    let some data := env.header.moduleData[i]?
      | throwError "missing module data"
    for info in data.constants do
      if let .axiomInfo _ := info then
        throwError "new axiom"
      if !info.isUnsafe then
        for a in (← collectAxioms info.name) do
          unless #[`propext, `Classical.choice, `Quot.sound].contains a do
            throwError "unapproved axiom"
    IO.println s!"AUDITED {mod}"
"""
audit = audit.replace(
    "MODULES", "#["+",".join('"'+m+'"' for m in sorted(done))+"]"
)

(root/"Audit.lean").write_text(audit)
subprocess.run(["lean", "Audit.lean"], cwd=root, check=True)

if failed:
    raise SystemExit("Unfinished modules: "+str(failed))
