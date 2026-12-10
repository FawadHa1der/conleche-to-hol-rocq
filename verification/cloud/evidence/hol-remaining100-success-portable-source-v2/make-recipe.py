"""Pure concrete recipe assembly. Returned commands are not dispatched or written."""
import ast,datetime,hashlib,re
from pathlib import Path
ROOT=Path('/workspace/conleche-to-hol-rocq');C=ROOT/'verification/cloud';E=C/'evidence'
HERE=E/'hol-remaining100-success-portable-source-v2';WORKER=HERE/'worker.py'
RUNNER=C/'linux_job.py';JOBS=Path('/workspace/.proof-native/hol-remaining100-success-portable-jobs-v1')
PYTHON='/opt/codex/runtimes/codex-primary-runtime/dependencies/python/bin/python3.12'
PYTHON_SHA='fa67443527ed9647f760d807e2a38f26340757123e643c4639cf273ed15d5ea7'
RUNNER_SHA='d6b55adeaba14a255d411e9fc37bad94a2850e5d0db41ea666de44f3a1c90de6'

def worker_functions(raw):
    if type(raw)is not bytes or hashlib.sha256(raw).hexdigest()!=WORKER_SHA:raise ValueError('frozen worker bytes required')
    names={'need','same','lexical','sha_text','positive','timestamp','descriptor','part_sizes','validate_binding'}
    tree=ast.parse(raw);nodes=[n for n in tree.body if isinstance(n,ast.Assign) or isinstance(n,ast.FunctionDef) and n.name in names]
    if {n.name for n in nodes if isinstance(n,ast.FunctionDef)}!=names:raise ValueError('exact pure worker closure')
    ns={'Path':Path,'re':re,'datetime':datetime}
    exec(compile(ast.Module(body=nodes,type_ignores=[]),str(WORKER),'exec',dont_inherit=True,optimize=0),ns)
    return ns

def make_recipe(worker_raw,binding,binding_sha):
    w=worker_functions(worker_raw);w['sha_text'](binding_sha)
    pins=w['validate_binding'](binding,OUTER_TEMPLATE)
    pins.update({str(w['BINDING']):binding_sha,str(WORKER):WORKER_SHA,str(RUNNER):RUNNER_SHA,
                 PYTHON:PYTHON_SHA,str(HERE/'exact-source-dispatch-guard.py.txt'):LOADER_SHA})
    child=[PYTHON,'-I','-B','-c',LOADER,str(WORKER),WORKER_SHA,binding_sha]
    sizes=w['part_sizes'](binding['archive']['bytes']);out=w['OUT']
    outputs=[str(out/(w['ARCHIVE'].name+'.part-'+str(i).zfill(3))) for i in range(len(sizes))]
    outputs += [str(out/'independent-verification.json'),str(out/'parts-manifest.json')]
    runner=[PYTHON,'-I','-B','-c',LOADER,str(RUNNER),RUNNER_SHA,'--cwd',str(ROOT),'--evidence',str(JOBS),
            '--timeout','600','--rss-gib','2','--reserve-gib','7','--lock','/workspace/.proof-linux/proof.lock']
    for path in sorted(pins):runner+=['--input',path]
    for path in outputs:runner+=['--output',path]
    runner+=['--',*child]
    return {'schema':'hol_remaining100_success_portable_concrete_recipe_v1',
        'scope':'independent byte-level decoding and portable split only; no compiler or mathematical acceptance',
        'binding':{'path':str(w['BINDING']),'sha256':binding_sha},'original_archive':binding['archive'],
        'worker':{'path':str(WORKER),'sha256':WORKER_SHA},'runner':{'path':str(RUNNER),'sha256':RUNNER_SHA},
        'python':{'path':PYTHON,'sha256':PYTHON_SHA},'exact_input_sha256':dict(sorted(pins.items())),
        'worker_command_argv':child,'runner_command_argv':runner,'job_evidence_root':str(JOBS),
        'destination':str(out),'expected_output_paths':outputs,'expected_part_sizes':sizes,
        'policy':{'rss_cap_bytes':2*2**30,'reserve_bytes':7*2**30,'timeout_seconds':600,'sampling_seconds':0.1,'lock':'/workspace/.proof-linux/proof.lock'},
        'minimum_headroom_bytes':9*2**30,'minimum_free_disk_bytes':4*2**30,
        'later_history_role':'ordinary_proof_or_audit','actual_job':None,'actual_terminal_collection':None,
        'actual_root_activation':None,'actual_fresh_absence':None,'actual_resources':None,'actual_portable_parts':None,
        'ready':False,'execution_authorization':False,'compiler_launch_authorized':False,'proof_acceptance':False,'full_port_complete':False}

WORKER_SHA='7168d6004360732d37a0f91d2bc3fab5d7e97e53816bb30b88aef0118d5ecab2'
LOADER='import hashlib,os,stat,sys\nfrom pathlib import Path\ndef need(v,m):\n    if not v:raise RuntimeError(m)\ndef identity(s):return tuple(getattr(s,"st_"+k)for k in ("mode","uid","gid","dev","ino","nlink","size","mtime_ns","ctime_ns"))\ndef bound(raw,digest,retain=True):\n    need(type(raw)is str and type(digest)is str and len(digest)==64 and all(c in "0123456789abcdef"for c in digest),"source identity")\n    p=Path(raw);need(p.is_absolute()and str(p)==raw and ".."not in p.parts and all(x!=".env"and not x.endswith(".env")for x in p.parts),"canonical non-env path")\n    for a in reversed(p.parents):\n        s=a.lstat();need(stat.S_ISDIR(s.st_mode)and not stat.S_ISLNK(s.st_mode)and a.resolve(strict=True)==a,"canonical real ancestor")\n    before=p.lstat();need(stat.S_ISREG(before.st_mode)and before.st_nlink==1 and p.resolve(strict=True)==p,"single-link regular source")\n    h=hashlib.sha256();chunks=[]\n    with p.open("rb")as stream:\n        need(identity(os.fstat(stream.fileno()))==identity(before),"opened source identity")\n        while chunk:=stream.read(1048576):\n            h.update(chunk)\n            if retain:chunks.append(chunk)\n        need(identity(os.fstat(stream.fileno()))==identity(before),"opened source changed")\n    need(identity(p.lstat())==identity(before)and p.resolve(strict=True)==p and h.hexdigest()==digest,"source path/hash changed")\n    return b"".join(chunks)\nneed(sys.flags.isolated and sys.flags.ignore_environment and sys.flags.no_user_site and sys.flags.optimize==0 and sys.dont_write_bytecode,"isolated unoptimized Python -I -B")\nfor name,value in os.environ.items():\n    need(not value or not(name in ("PYTHONPATH","PYTHONHOME","PYTHONSTARTUP","PYTHONOPTIMIZE","COQPATH","ROCQPATH","OCAMLPARAM","OCAMLRUNPARAM","GLIBC_TUNABLES")or name.startswith(("LD_","DYLD_"))),"active override "+name)\nneed(str(Path(sys.executable).resolve(strict=True))=="/opt/codex/runtimes/codex-primary-runtime/dependencies/python/bin/python3.12","selected interpreter")\nbound("/opt/codex/runtimes/codex-primary-runtime/dependencies/python/bin/python3.12","fa67443527ed9647f760d807e2a38f26340757123e643c4639cf273ed15d5ea7",False)\nneed(len(sys.argv)>=3,"exact source path/hash arguments")\np,h=sys.argv[1:3];source=bound(p,h);sys.argv=[p,*sys.argv[3:]]\nexec(compile(source,p,"exec",dont_inherit=True,optimize=0),{"__name__":"__main__","__file__":p,"__package__":None,"__spec__":None})\n'
LOADER_SHA='3a849524ca01835662229b06f66dd545f70bba0bdf99bf752fcf912083aad694'
OUTER_TEMPLATE={'actual_command_request': None, 'actual_session_id': None, 'actual_terminal': None, 'argv': ['/opt/codex/runtimes/codex-primary-runtime/dependencies/python/bin/python3.12', '-I', '-B', '-c', 'import hashlib,os,stat,sys\nfrom pathlib import Path\ndef need(v,m):\n    if not v:raise RuntimeError(m)\ndef identity(s):return tuple(getattr(s,"st_"+k)for k in ("mode","uid","gid","dev","ino","nlink","size","mtime_ns","ctime_ns"))\ndef bound(raw,digest,retain=True):\n    need(type(raw)is str and type(digest)is str and len(digest)==64 and all(c in "0123456789abcdef"for c in digest),"source identity")\n    p=Path(raw);need(p.is_absolute()and str(p)==raw and ".."not in p.parts and all(x!=".env"and not x.endswith(".env")for x in p.parts),"canonical non-env path")\n    for a in reversed(p.parents):\n        s=a.lstat();need(stat.S_ISDIR(s.st_mode)and not stat.S_ISLNK(s.st_mode)and a.resolve(strict=True)==a,"canonical real ancestor")\n    before=p.lstat();need(stat.S_ISREG(before.st_mode)and before.st_nlink==1 and p.resolve(strict=True)==p,"single-link regular source")\n    h=hashlib.sha256();chunks=[]\n    with p.open("rb")as stream:\n        need(identity(os.fstat(stream.fileno()))==identity(before),"opened source identity")\n        while chunk:=stream.read(1048576):\n            h.update(chunk)\n            if retain:chunks.append(chunk)\n        need(identity(os.fstat(stream.fileno()))==identity(before),"opened source changed")\n    need(identity(p.lstat())==identity(before)and p.resolve(strict=True)==p and h.hexdigest()==digest,"source path/hash changed")\n    return b"".join(chunks)\nneed(sys.flags.isolated and sys.flags.ignore_environment and sys.flags.no_user_site and sys.flags.optimize==0 and sys.dont_write_bytecode,"isolated unoptimized Python -I -B")\nfor name,value in os.environ.items():\n    need(not value or not(name in ("PYTHONPATH","PYTHONHOME","PYTHONSTARTUP","PYTHONOPTIMIZE","COQPATH","ROCQPATH","OCAMLPARAM","OCAMLRUNPARAM","GLIBC_TUNABLES")or name.startswith(("LD_","DYLD_"))),"active override "+name)\nneed(str(Path(sys.executable).resolve(strict=True))=="/opt/codex/runtimes/codex-primary-runtime/dependencies/python/bin/python3.12","selected interpreter")\nbound("/opt/codex/runtimes/codex-primary-runtime/dependencies/python/bin/python3.12","fa67443527ed9647f760d807e2a38f26340757123e643c4639cf273ed15d5ea7",False)\nneed(len(sys.argv)>=3,"exact source path/hash arguments")\np,h=sys.argv[1:3];source=bound(p,h);sys.argv=[p,*sys.argv[3:]]\nexec(compile(source,p,"exec",dont_inherit=True,optimize=0),{"__name__":"__main__","__file__":p,"__package__":None,"__spec__":None})\n', '/workspace/conleche-to-hol-rocq/verification/cloud/evidence/hol-remaining100-success-preservation-outer-source-v2/launcher.py', 'd855a64849aa0e4280fecb3ebdb19d8458505ec44909d82154b9881e42c69949', 'd855a64849aa0e4280fecb3ebdb19d8458505ec44909d82154b9881e42c69949', None], 'compiler_launch_authorized': False, 'cwd': '/workspace/conleche-to-hol-rocq', 'execution_authorization': False, 'full_port_complete': False, 'only_null_slot': 'final exact root disposition SHA256 after issuance', 'proof_acceptance': False, 'root_disposition_path': '/workspace/conleche-to-hol-rocq/verification/cloud/hol-remaining100-success-preservation-outer-root-disposition-v2.json', 'schema': 'hol_remaining100_success_preservation_outer_command_template_v1'}
