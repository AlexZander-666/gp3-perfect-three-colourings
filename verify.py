"""Cold, single-threaded verification for a clean source checkout with pinned packages."""
from pathlib import Path
import os, json, hashlib, subprocess, re, sys, time
root=Path(__file__).resolve().parent / "Lean"
os.chdir(root)
os.environ.update(LEAN_NUM_THREADS="1",GIT_OPTIONAL_LOCKS="0")
def run(*args):
    return subprocess.check_output(args,stderr=subprocess.STDOUT,text=True)
def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()
def require(b,msg):
    if not b: raise RuntimeError(msg)
def audit(txt, targets):
    matches=re.findall(r"^'([^']+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])\s*$",txt,re.M)
    require(len(matches)==len(targets) and set(dict(matches))==set(targets),"missing or repeated declaration")
    for t,s in matches:
        require(not s or {x.strip() for x in s.split(",")} <= {"Classical.choice","propext","Quot.sound"},t)
    print("Audited",len(matches),"declarations",flush=True)
def order():
    mods=[]
    def visit(m):
        if m in mods:return
        for line in Path(m+".lean").read_text().splitlines():
            if line.startswith("import ") and not line.startswith("import Mathlib."):
                visit(line.split()[1])
        mods.append(m)
    visit("Audit69")
    require(set(mods)=={f.stem for f in root.glob("*.lean")},"project closure differs")
    return mods
def main():
    mods=order()
    mode=sys.argv[1]
    require(mode in ("build","kernel"),"use build or kernel")
    initial={p:digest(p) for p in root.iterdir() if p.is_file()}
    print(run("lean","--version"),flush=True)
    for p in json.loads(Path("lake-manifest.json").read_text())["packages"]:
        d=Path(".lake/packages")/p["name"]
        git=lambda *a:run("git","-C",d,*a).strip()
        require(git("rev-parse","HEAD")==p["rev"] and not git("status","--porcelain","--untracked-files=no"),p["name"])
        print(p["name"],p["rev"],flush=True)
    destination=Path(".lake/build/lib/lean")
    env=run("lake","env","printenv","LEAN_PATH").strip().splitlines()[-1]
    os.environ["LEAN_PATH"]=str(destination.absolute())+os.pathsep+env
    if mode=="build":
        require(not Path(".lake/build").exists(),"clean project build required")
        destination.mkdir(parents=True)
    for m in mods:
        src=Path(m+".lean")
        obj=destination/(m+".olean")
        args=["lean","-j1","-DwarningAsError=true","-o",str(obj),str(src)] if mode=="build" else ["leanchecker","-v",m]
        print("$"," ".join(args),digest(src),flush=True)
        start=time.monotonic()
        proc=subprocess.run(args,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        print(proc.stdout,end="")
        print("exit",proc.returncode,"seconds",round(time.monotonic()-start,3),flush=True)
        proc.check_returncode()
        if mode=="build" and m=="Audit69":
            audit(proc.stdout,re.findall(r"^#print axioms (\S+)",src.read_text(),re.M))
        if mode=="kernel":require("replaying "+m in proc.stdout,"no replay")
    require(all(digest(f)==s for f,s in initial.items()),"source changed")
    print("PASS",mode,len(mods),"modules")
if __name__=="__main__":main()
