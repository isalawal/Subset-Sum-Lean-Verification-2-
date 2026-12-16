from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
import hashlib,itertools,json,os,platform,re,subprocess

MINIMUM = 327
v = Path("verify.py").resolve()
s = v.read_text()

assert subprocess.check_output(
    ["git","hash-object",str(v)],text=True
).strip()=="4d0d49a4a03f62f209296c4fa5b6911fe1cee6c6"

ns={"__file__":str(v)}

exec(compile(
    s.split('\nfor m in ["AliasPacket51",',1)[0],
    str(v),"exec"
),ns)

root,cache,done,failed=(
    ns[k] for k in ("root","cache","done","failed")
)

restore,save,digest=(
    ns[k] for k in
    ("restore_module","save_module","digest")
)

paths,deps,hashes,order={},{},{},[]

def H(x):
    return hashlib.sha256(x.encode()).hexdigest()

def visit(m):
    if m in paths:
        return
    p=paths[m]=root/(m.replace(".","/")+".lean")
    deps[m]=[
        d for d in re.findall(
            r"^import\s+(\S+)",p.read_text(),re.M
        )
        if d.split(".")[0] not in ns["allowed"]
    ]
    for d in deps[m]:
        visit(d)
    hashes[m]=digest(p)
    order.append(m)

for m in [
    "AliasPacket51",
    "TableBudget51",
    "TableRealization51"
]:
    visit(m)

assert len(order)==477,len(order)

seed=hashlib.sha256(
    v.read_bytes()
    +subprocess.check_output(["lean","--version"])
    +b"d13f23b723b8a846827a245b89c10fc7d3f11612"
    +platform.machine().encode()
)

base=os.environ["LEAN_PATH"].split(":")
entries={p.name for p in cache.iterdir()}

def keychain(path):
    h=seed.copy()
    h.update(path.encode())
    prefix=h.hexdigest()
    for m in order:
        prefix=H(prefix+"|"+m+"|"+hashes[m])
        yield m,cache/prefix

def valid(m,entry):
    try:
        meta=json.loads(
            (entry/"manifest.json").read_text()
        )
        p=paths[m]
        return (
            p.with_suffix(".olean").name in meta
            and all(
                Path(n).name==n
                and n.startswith(p.stem+".")
                and not n.endswith(".lean")
                and digest(entry/n)==h
                for n,h in meta.items()
            )
        )
    except (OSError,ValueError,TypeError,AttributeError):
        return False

orders=itertools.chain(
    [tuple(base[2:]),tuple(sorted(base[2:]))],
    itertools.permutations(base[2:])
    if len(base[2:])<=10 else []
)

best=[]
selected=None
checked=set()

for tail in orders:
    path=":".join(base[:2]+list(tail))
    chain=keychain(path)
    m,entry=next(chain)

    if entry.name not in entries or path in checked:
        continue

    checked.add(path)
    found=[]

    for m,entry in itertools.chain([(m,entry)],chain):
        if entry.name not in entries or not valid(m,entry):
            break
        found.append(m)

    if len(found)>len(best):
        best,selected=found,path

print("Validated cached modules:",len(best),flush=True)

if len(best)<MINIMUM:
    raise SystemExit(
        "STOP: insufficient cache; no compilation started"
    )

os.environ["LEAN_PATH"]=selected
legacy=dict(keychain(selected))

dag={}
for m in order:
    dag[m]="dag-"+H("|".join(
        [next(iter(legacy.values())).name,m,hashes[m]]
        +[dag[d] for d in deps[m]]
    ))

for m in best:
    if not restore(paths[m],legacy[m]):
        raise SystemExit("STOP: cache restore failed "+m)
    done.add(m)
    print("REUSED",m,flush=True)

for m in order:
    if m in done or not all(d in done for d in deps[m]):
        continue
    p = paths[m]
    if restore(p,legacy[m]) or restore(p,cache/dag[m]):
        done.add(m)
        print("REUSED",m,flush=True)

protected = set(order[:327]) | set("""
RetunedTrial HereditaryBudget Profile Wire50 Submission.Statement Submission.ScanCorrectness Box PrimeBase Binomial49 Dyadic51 RawBudget51 HereditaryCube JointDraw Wrap50 Submission.ExecutionBridge Submission.FallbackProgram Rates49 Submission.MergeMath Stage48.bounds.proof.Absorb Tape PrimeCounts FiniteLaw51 HereditaryFinset Guard49 Submission.ScanCutpoints Stage48.bounds.proof.Watchdog Verifier Submission.HalfSums Relocate Stage49.bounds.proof.PrefixLaw Law Stage48.ram.proof.Words FiniteReal51 PrimeDensityPort51 ShatteringBridge Submission.ScanSimulation Loss49 Official CollisionBridge Raw50 Phases Submission.PrefixCutpoints Submission.CopySimulation Retry Coupling Submission.BootstrapSimulation Submission.MergeState Submission.OfficialBounds Submission.FallbackComposition Words Stage49.bounds.proof.Dispatch Shuffle Stage49.bounds.proof.Timer Schedule SplitCode Stage49.ram.proof.Ties Submission.MergeMemory Submission.MergePaths Protected Stage49.bounds.proof.Capacity PrimeCode Labels Stage49.ram.proof.Prefix Ranks Submission.MergeContent PrimeMenu Stage49.bounds.proof.Charged Submission.OuterLoop Submission.SeedBuffers Submission.SetupRAM Submission.GenerateRAM Submission.UnconditionalRAM Horizon Resume Certify Assemble Transfer ProbabilityBridge51 OpeningLaw51 SuffixLaw51 ReferenceOrder51 FiniteComposition51 PlanOrder51 JointSuccess51 PrefixTransport51 RiskRefine51 SeparationTransport51 CandidateSuccess51 BankTransport51 MaskTransport51 ConcretePrefix51 PhaseValues51
""".split())
protected.update({"V44Prime","SpectrumBridge","RowTransport51"})
protected.update({"Fourier","Assembly51","LayerTransfer"})
protected.update({"Dyadic","Decision","SmallLayerTheorem","Sampling","Keys"})
protected.update({"Quarter","Checksums","Grouping","Combined","Coverage44"})
protected.update({"Joint","HitMass"})
assert len(protected)==437
assert H("\n".join(sorted(protected)))=="65de203190b9f28263dea71d1e8b68c49ca544ef8d02383f6a1f9ef45ca8b7c7"
print("Validated total restored modules:",len(done),flush=True)
if protected-done:
    raise SystemExit("STOP: protected cache missing "+str(sorted(protected-done)))
print("ALL 437 PREVIOUSLY AUDITED MODULES RESTORED",flush=True)

def work(m):
    p=paths[m]
    entry=cache/dag[m]

    if restore(p,legacy[m]):
        print("REUSED",m,flush=True)
        return True

    if restore(p,entry):
        save(p,legacy[m])
        print("REUSED",m,flush=True)
        return True

    print("BEGIN",m,flush=True)

    r=subprocess.run([
        "lean","-j1","-DElab.async=false",
        "-s","65536","-o",
        str(p.with_suffix(".olean").relative_to(root)),
        str(p.relative_to(root))
    ],cwd=root)

    if r.returncode:
        print("FAILED",m,flush=True)
        return False

    save(p,legacy[m])
    save(p,entry)

    print("COMPILED",m,flush=True)
    return True

with ThreadPoolExecutor(max_workers=2) as pool:
    while True:
        pending=[
            m for m in order
            if m not in done and m not in failed
        ]
        if not pending:
            break

        ready=[
            m for m in pending
            if all(d in done for d in deps[m])
        ]
        if not ready:
            failed.update(pending)
            break

        futures={m:pool.submit(work,m) for m in ready}

        for m,f in futures.items():
            try:
                (done if f.result() else failed).add(m)
            except Exception as e:
                print("FAILED",m,repr(e),flush=True)
                failed.add(m)

exec(compile(
    s[s.index('\naudit = "import Lean\\n"'):],
    str(v),"exec"
),ns)
