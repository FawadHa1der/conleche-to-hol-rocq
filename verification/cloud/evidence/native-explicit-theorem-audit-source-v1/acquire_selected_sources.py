"""Authorized finite plain copy of inventory-pinned nightly .lean source only."""
import gzip
import hashlib
import json
import os
from pathlib import Path
import stat
import sys

OUT=Path(__file__).resolve().parent;C=OUT.parents[1];REPO=C.parent.parent
ROOT=Path('/workspace/.proof-native/native-tools/lean/lean-4.37.0-nightly-2026-10-20-linux/src/lean')
NAMES=['Lean/Expr.lean','Lean/Declaration.lean','Lean/Level.lean',
 'Lean/Util/FoldConsts.lean','Lean/Util/CollectAxioms.lean',
 'Lean/Elab/Command.lean','Lean/Elab/Print.lean','Lean/Elab/Frontend.lean',
 'Lean/Elab/BuiltinEvalCommand.lean','Lean/LoadDynlib.lean','Init/Util.lean',
 'Lean/Compiler/CSimpAttr.lean','Lean/Compiler/ExternAttr.lean',
 'Lean/Compiler/ImplementedByAttr.lean','Lean/Compiler/InitAttr.lean',
 'Lean/Elab/ComputedFields.lean','Lean/Data/Name.lean','Lean/Shell.lean','Lean/Elab/Eval.lean']
allowed={str(ROOT/n)for n in NAMES}
def deny(event,args):
    if event in ('subprocess.Popen','os.system','os.fork','os.posix_spawn'):raise AssertionError('no external command')
    if event in ('open','os.scandir','os.listdir')and args and isinstance(args[0],(str,bytes,os.PathLike)):
        p=os.path.abspath(os.fsdecode(args[0]))
        if p.startswith('/workspace/.proof-native/')and(event!='open'or p not in allowed):raise AssertionError('unselected source/prefix access: '+p)
        if p=='/proc'or p.startswith('/proc/'):raise AssertionError('no process reads')
sys.addaudithook(deny)
def sha(b):return hashlib.sha256(b).hexdigest()
invpath=C/'evidence/native-toolchain-v1/install-20261203T230454Z-ud4m4adg/conagua-inventory.json.gz'
invraw=invpath.read_bytes();assert sha(invraw)=='085277597d0c720120b81d3876047a82be1f07212e8927134c526f6071f702f4'
acqpath=C/'evidence/native-tool-observer-interface-v1/source-acquisition.json'
acqraw=acqpath.read_bytes();assert sha(acqraw)=='0854f3d3cf6ee1fcf0ba316d12b0190c09499e2d128e869c8cd6166bbd600c84'
inv=json.loads(gzip.decompress(invraw));old=json.loads(acqraw)
assert any(p.startswith(str(ROOT)+'/')and row['source_commit']=='c260aee449e6bda694d253413ba713249803b4cb'for p,row in old['sources'].items())
prefix='lean-4.37.0-nightly-2026-10-20-linux/src/lean/'
identities={}
def identity(p):
    s=p.lstat();return [s.st_dev,s.st_ino,stat.S_IFMT(s.st_mode),s.st_nlink,s.st_size,s.st_mtime_ns,s.st_ctime_ns]
def bind(p):
    assert p.resolve(strict=True)==p
    for q in (p,*p.parents):
        now=identity(q)
        if q==p:assert now[2]==stat.S_IFREG
        else:assert now[2]==stat.S_IFDIR
        if str(q)in identities:assert identities[str(q)]==now
        identities[str(q)]=now
def guarded(p):
    bind(p);before=identity(p);fd=os.open(p,os.O_RDONLY|os.O_NONBLOCK|os.O_NOFOLLOW)
    try:
        st=os.fstat(fd);assert [st.st_dev,st.st_ino,stat.S_IFMT(st.st_mode),st.st_nlink,st.st_size,st.st_mtime_ns,st.st_ctime_ns]==before
        with os.fdopen(fd,'rb',closefd=False)as f:b=f.read()
    finally:os.close(fd)
    bind(p);return b
rows={}
for n in NAMES:
    expected=inv[prefix+n];p=ROOT/n;b=guarded(p)
    assert sha(b)==expected['sha256']and len(b)==expected['size']
    target=OUT/'selected-nightly'/n;target.parent.mkdir(parents=True,exist_ok=True)
    with target.open('xb')as f:f.write(b)
    assert not target.is_symlink()and target.stat().st_nlink==1and target.resolve()==target and target.read_bytes()==b
    rows[n]={'original':str(p),'inventory_key':prefix+n,'sha256':sha(b),'bytes':len(b),'snapshot':str(target.relative_to(REPO)),'source_identity':identities[str(p)]}
for n,row in rows.items():assert sha(guarded(ROOT/n))==row['sha256']
assert invpath.read_bytes()==invraw and acqpath.read_bytes()==acqraw
record={'schema':'native_explicit_theorem_audit_selected_source_acquisition_v1',
 'scope':'Finite inventory-pinned bundled .lean sources; no selected binary or runtime observation.',
 'expected_selected_commit':'c260aee449e6bda694d253413ba713249803b4cb',
 'commit_authority':'Retained distribution inventory and observer source-provenance record; no independently verified Git checkout.',
 'independent_Git_source_identity':False,'inventory':{'path':str(invpath),'sha256':sha(invraw)},
 'prior_source_provenance':{'path':str(acqpath),'sha256':sha(acqraw)},
 'files':rows,'source_path_identities':identities,'all_source_bytes_unchanged_after_copy':True,
 'exclusive_plain_copies_and_full_readback':True,'missing_requested_source':['src/shell/lean.cpp'],
 'actual_compiler_or_runtime_executed':False,'compiled_provider_authenticated':False,
 'proof_acceptance':False,'full_port_complete':False}
with (OUT/'selected-source-acquisition-v1.json').open('x')as f:json.dump(record,f,indent=2,sort_keys=True);f.write('\n')
print(json.dumps({'files':len(rows),'bytes':sum(r['bytes']for r in rows.values()),
 'record_sha256':sha((OUT/'selected-source-acquisition-v1.json').read_bytes()),'source_paths':NAMES}))
