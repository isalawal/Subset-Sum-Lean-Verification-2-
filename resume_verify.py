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

# Preserve the exact 477-module numerical prefix; append only new dependencies.
for m in ['CanonicalLocal51', 'DirectInterval51', 'PrefixMenuFields51', 'RecoveryTransport51', 'Packed50', 'Signed50', 'Support', 'Stage49.ram.proof.Recovery', 'SparseSet50', 'Compact50', 'Pass50', 'Stage49.bounds.proof.Reserve', 'Exact50', 'Code50', 'Run50', 'Move50', 'Lookup51', 'Enum51', 'Compose51', 'ComposeBanks51', 'BuildBoth51', 'LayoutLookup51', 'Allocator51', 'PackWeights51', 'PrepScalars51', 'PackedKeys51', 'CoreDims51', 'GatherCores51', 'Handoff51', 'MiddleBanks51', 'Ordinary51', 'Arena51', 'PrimeSuccess51', 'Reach', 'WordDP', 'Hybrid', 'Stage49.ram.proof.Driver', 'Solver', 'ProbeRAM', 'Digits50', 'Borrow50', 'Carry50', 'Open50', 'PrimeTrace51', 'DirectScan51', 'Frames51', 'EmitStore50', 'Saturate50', 'Scalar50', 'EmitLoop50', 'RetryMask50', 'Check50', 'Mask50', 'Find50', 'Emit50', 'MaskCost50', 'Layout50', 'Endgame50', 'Start50', 'Join50', 'Opening51', 'Route51', 'Routed51', 'DirectBuild51', 'AliasPrimary51', 'Stage49.ram.proof.Lookup', 'AliasVisit51', 'AliasTraverse51', 'FrozenCharge51', 'ConcreteCell51', 'DirectArms51', 'DirectMerge51', 'DirectSelect51', 'RouteOutputs51', 'DirectBoundary51', 'DirectResources51', 'DirectCoreCounts51', 'DirectRouteBridge51', 'LabelBank51', 'ResidualEmit51', 'PacketMul51', 'PhysicalTape51', 'RankRuns51', 'Representative51', 'ResidualTrace51']:
    visit(m)
assert len(order)==562,len(order)
visit("FinalConcrete51")
assert len(order)==563,len(order)
visit("FinalAliasLaw51")
assert len(order)==564,len(order)
visit("FinalNumericalRecovery51")
assert len(order)==565,len(order)
visit("RankVectorTransport51")
visit("ConcreteRankTransport51")
assert len(order)==567,len(order)
visit("CanonicalRisk51")
assert len(order)==573,len(order)
visit("RAMSecondary51")
assert len(order)==574,len(order)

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
protected.update({"Split","Occupancy44","Hit"})
protected.update({"Sparse","Physical","Coverage","Slots","Rows","Visits"})
protected.update({"Packets","Discrepancy","JointDecision","Stage49.reduction.Frozen","WitnessPhase","Nibble","Shared50","Isolation50","Round50","Tail50","Honesty50","Tables50","Primary50","Labels50","Coverage50"})
protected.update({'Algebra50','Bank50','Combined50','Coupled50','Decode50','Fit50','FrozenWork50','GuardedBank50','Ideal50','Inverse50','Isolated50','Menu50','Overflow50','Rate50','Work50'})
protected.add('TableRealization51')
assert len(protected)==477
assert set(order[:477])==protected
assert H("\n".join(sorted(protected)))=="a5c38b8bf9023b9c3d2fc10af15b66aaec0fc9491604e3efe9362567fd01a950"
protected.update(['AliasPrimary51', 'AliasTraverse51', 'AliasVisit51', 'Allocator51', 'Arena51', 'Borrow50', 'BuildBoth51', 'Carry50', 'Check50', 'Code50', 'Compact50', 'Compose51', 'ComposeBanks51', 'CoreDims51', 'Digits50', 'DirectArms51', 'DirectBoundary51', 'DirectBuild51', 'DirectMerge51', 'DirectScan51', 'DirectSelect51', 'Emit50', 'EmitLoop50', 'EmitStore50', 'Endgame50', 'Enum51', 'Exact50', 'Find50', 'Frames51', 'GatherCores51', 'Handoff51', 'Hybrid', 'Join50', 'LabelBank51', 'Layout50', 'LayoutLookup51', 'Lookup51', 'Mask50', 'MaskCost50', 'MiddleBanks51', 'Move50', 'Open50', 'Opening51', 'Ordinary51', 'PackWeights51', 'Packed50', 'PackedKeys51', 'Pass50', 'PrefixMenuFields51', 'PrepScalars51', 'PrimeSuccess51', 'PrimeTrace51', 'ProbeRAM', 'RankRuns51', 'Reach', 'Representative51', 'ResidualEmit51', 'ResidualTrace51', 'RetryMask50', 'Route51', 'RouteOutputs51', 'Routed51', 'Run50', 'Saturate50', 'Scalar50', 'Signed50', 'Solver', 'SparseSet50', 'Stage49.bounds.proof.Reserve', 'Stage49.ram.proof.Driver', 'Stage49.ram.proof.Lookup', 'Stage49.ram.proof.Recovery', 'Start50', 'Support', 'WordDP'])
assert len(protected)==552
assert H("\n".join(sorted(protected)))=="67b393284bc9c6c51a807cbbb65c472dddbb6b62c2836eceb33424fef53f8d0f"
protected.update(['DirectRouteBridge51', 'FrozenCharge51', 'PacketMul51', 'PhysicalTape51', 'RecoveryTransport51'])
assert len(protected)==557
assert H("\n".join(sorted(protected)))=="ee1af67923c959e1fc8a137f8d4449c6be428ee9c0e48e9c8a8b170e9cb51582"
protected.update(['CanonicalLocal51', 'ConcreteCell51', 'DirectInterval51', 'DirectResources51'])
assert len(protected)==561
assert H("\n".join(sorted(protected)))=="7b38ddee72261c46e410e7ff2117533d5791754dbc5ab86452ec875d26220ccc"
protected.add("DirectCoreCounts51")
assert len(protected)==562
assert H("\n".join(sorted(protected)))=="951bf1c7ca5d7fbda0dfcd60b3c6027f5c35b642a54e4bb426fb318371132c12"
protected.add("FinalConcrete51")
assert len(protected)==563
assert H("\n".join(sorted(protected)))=="2cc05a01e307960d4efa21d4678e3d1c0a0cbc5e4d151e7478a1ee52327fde09"
protected.add("FinalAliasLaw51")
assert len(protected)==564
assert H("\n".join(sorted(protected)))=="8c255a0712d02d33e87374374e9c58091f4be02a3cabbbf076c8ee1759ec9303"
protected.add("FinalNumericalRecovery51")
assert len(protected)==565
assert set(order[:565])==protected
assert H("\n".join(sorted(protected)))=="a2d984d01d3533f4c7f188c6d76ce8d0e0eb9a6fd0c7583a8a3cbdb55aff8c9a"
protected.update({"RankVectorTransport51","ConcreteRankTransport51"})
protected.add("WeightedJointTransport51")
assert len(protected)==568 and set(order[:568])==protected
protected.update({"SequentialHistory51","RowCallbacks51"})
assert len(protected)==570 and set(order[:570])==protected
protected.update({"RecoveryCallbacks51","SupportedContracts51","CanonicalRisk51"})
assert len(protected)==573 and set(order[:573])==protected
print("Validated total restored modules:",len(done),flush=True)
if protected-done:
    raise SystemExit("STOP: protected cache missing "+str(sorted(protected-done)))
print("ALL 573 PREVIOUSLY AUDITED MODULES RESTORED",flush=True)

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
        "lean","-j1","-DElab.async=false","-Ddebug.proofAsSorry=false",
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

# Strict audit of every successfully compiled module. Fail if any target is
# blocked or failed. Never create diagnostic proof placeholders.
exec(compile(
    s[s.index('\naudit = "import Lean\\n"'):],
    str(v),"exec"
),ns)
