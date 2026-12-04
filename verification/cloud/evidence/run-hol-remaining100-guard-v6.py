"""Exact-buffer pre-import root guard for the single reviewed HOL V6 launch."""
import hashlib, json, os, stat, sys
from pathlib import Path
def require(value,message):
    if not value:raise RuntimeError(message)
def bind(path,digest):
    path=Path(path);before=path.lstat()
    require(path.resolve(strict=True)==path and stat.S_ISREG(before.st_mode),'noncanonical input '+str(path))
    content=path.read_bytes();after=path.lstat()
    require(hashlib.sha256(content).hexdigest()==digest,'changed input '+str(path))
    require(all(getattr(before,k)==getattr(after,k)for k in ('st_dev','st_ino','st_mode','st_nlink','st_size','st_mtime_ns','st_ctime_ns')),'changed identity '+str(path))
    return content
require(sys.flags.isolated and sys.flags.ignore_environment and sys.flags.no_user_site and sys.flags.optimize==0 and sys.dont_write_bytecode,'isolated unoptimized Python required')
python=Path('/opt/codex/runtimes/codex-primary-runtime/dependencies/python/bin/python3.12')
require(Path(sys.executable).resolve(strict=True)==python,'selected Python')
bind(python,'fa67443527ed9647f760d807e2a38f26340757123e643c4639cf273ed15d5ea7')
for name,value in os.environ.items():
    require(not value or not(name in ('PYTHONPATH','PYTHONHOME','PYTHONSTARTUP','PYTHONOPTIMIZE','COQPATH','ROCQPATH','OCAMLPARAM','OCAMLRUNPARAM','GLIBC_TUNABLES')or name.startswith(('LD_','DYLD_'))),'active runtime override '+name)
C=Path('/workspace/conleche-to-hol-rocq/verification/cloud')
launcher=C/'evidence/launch-hol-remaining100-actual-v6.py'
source=bind(launcher,'e16ad264c9e9fc517bc2f2fb0da75bec5c84b7b12e38595a08296be0cd9a39e8')
plan=json.loads(bind(C/'remaining100-outer-launch-candidate-v6.json','e2c56629b3509dfe79ed9bd4a89fedfac4af8da3174e80ee9551bc6b57df87b2'))
for path,digest in plan['source_pins'].items():bind(path,digest)
producer=json.loads(bind(C/'remaining100-linux-plan-v3.json',plan['producer_plan_sha256']))
for path,digest in producer['source_and_helper_pins'].items():bind(path,digest)
root=json.loads(bind(C/'hol-remaining100-outer-root-source-review-v6.json','8b6de596448171c853f57dd6babbda766bc0adf0365449b61abd367be784fa51'))
require(root['source_review_passed']is True and root['blocking_findings']==[],'root clearance')
gate=C/'evidence/hol-remaining100-root-activation-v6/one-shot-gate.json'
gate_sha='414133270176cb4ad1df0160b34c034083b4a2448847412aca60e5516b59d481'
bind(gate,gate_sha)
sys.argv=[str(launcher),'--root-scheduling-gate',str(gate),'--root-scheduling-gate-sha256',gate_sha]
exec(compile(source,str(launcher),'exec',dont_inherit=True,optimize=0),{'__name__':'__main__','__file__':str(launcher)})
