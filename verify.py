import pathlib, re, subprocess

root = pathlib.Path("proofs").resolve()
done = set()
failed = set()
allowed = {"Mathlib", "Lean", "Init", "Std",
           "Batteries", "Aesop", "Qq"}

def build(m):
    if m in done:
        return
    if m in failed:
        raise RuntimeError("Blocked: "+m)

    p = root/(m.replace(".", "/")+".lean")
    for dep in re.findall(r"^import\s+(\S+)", p.read_text(), re.M):
        if dep.split(".")[0] not in allowed:
            build(dep)

    print("BEGIN", m, flush=True)
    r = subprocess.run([
        "lean", "-j1", "-DElab.async=false",
        "-s", "65536", "-o", str(p.with_suffix(".olean").relative_to(root)), str(p.relative_to(root))
    ], cwd=root)

    if r.returncode:
        failed.add(m)
        raise RuntimeError("FAILED "+m)

    done.add(m)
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
