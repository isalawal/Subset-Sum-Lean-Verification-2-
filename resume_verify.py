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
