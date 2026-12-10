"""Construct standalone CLI successor; no production observation or invocation."""
from pathlib import Path
import hashlib

C=Path(__file__).resolve().parents[2]
prior=C/'hol_stage2_artifact_observer_v2.py'
assert hashlib.sha256(prior.read_bytes()).hexdigest()=='bd9240c00b72f7be9227f7be047847bf71b51f2042fc26f436d2f07dbe6501b6'
source=prior.read_text()
source=source.replace('SOURCE-ONLY readonly artifact producer candidate V2 for G04.','Readonly artifact observer CLI source candidate for G04.',1)
source=source.replace('The CLI is deliberately closed. Private production IO is implemented for later\nindependent review and a separately authorized activation successor. Tests',
                      'The CLI implements only the frozen --catalog interface. Actual invocation\nrequires separate root-selected inputs and ordinary linux_job admission. Tests',1)
source=source.replace('import stat\n','import stat\nimport sys\n',1)
marker="def activate():\n    raise RuntimeError('source-only artifact observer; no root-authorized activation adapter exists')"
assert source.count(marker)==1
replacement='''def _catalog_ingress(path,ops):
    """Bounded canonical catalog bytes plus complete initial path identities."""
    path=str(path_text(path));capture=_Capture(ops)
    target,row=capture.bind(path)
    require(target==path and row['kind']=='regular','catalog must be a canonical regular file')
    expected=capture.raw[path]
    require(0<expected['size']<=MAX_CATALOG_BYTES,'catalog ingress byte-size bound')
    fd=capture.open_canonical(path);blocks=[];count=0
    try:
        while True:
            wanted=min(CHUNK_BYTES,MAX_CATALOG_BYTES-count+1)
            block=ops.read(fd,wanted)
            require(type(block)is bytes and len(block)<=wanted,'invalid catalog stream block')
            if not block:break
            count+=len(block)
            require(count<=expected['size']and count<=MAX_CATALOG_BYTES,'catalog bytes exceed captured size or bound')
            blocks.append(block)
        require(count==expected['size'],'catalog byte stream shorter than captured size')
        require(stat_record(ops.fstat(fd))==expected,'catalog identity changed across ingress read')
    finally:ops.close(fd)
    capture.bind(path);capture.complete_paths()
    return b''.join(blocks),dict(capture.paths)


def _observe_catalog_with_ops(path,source_path,interpreter_path,ops):
    """Source fixtures inject guarded IO; production binds all three CLI inputs."""
    selected=[str(path_text(p))for p in(path,source_path,interpreter_path)]
    require(len(set(selected))==3,'catalog/source/interpreter input paths collide')
    raw,initial_paths=_catalog_ingress(path,ops)
    catalog=catalog_from_bytes(raw)
    require(all(p in catalog['files']for p in selected),'catalog omits CLI catalog/source/interpreter input')
    document=_observe_with_ops(raw,ops)
    pin=hashlib.sha256(raw).hexdigest()
    for label in('before','after'):
        snapshot=document[label]
        require(snapshot['files'][path]==pin,'observed catalog bytes differ from ingress bytes')
        require(all(snapshot['paths'].get(p)==row for p,row in initial_paths.items()),'catalog ingress identities differ from complete observations')
    return canonical_json(document)


def _cli_with_ops(argv,interpreter_path,ops):
    require(type(argv)is list and len(argv)==3 and all(type(arg)is str for arg in argv)and argv[1]=='--catalog','exact --catalog command required')
    return _observe_catalog_with_ops(argv[2],argv[0],interpreter_path,ops)


def activate():
    # The frozen six-argument command selects isolated Python without bytecode
    # writes. Admission, exact source/interpreter input hashes, the shared lock,
    # deadlines and actual terminal collection belong to unchanged linux_job.
    require(sys.flags.isolated==1 and sys.flags.dont_write_bytecode==1 and sys.flags.ignore_environment==1 and sys.flags.no_user_site==1,'isolated -I -B interpreter required')
    raw=_cli_with_ops(sys.argv,sys.executable,_OS())
    written=sys.stdout.buffer.write(raw)
    require(type(written)is int and written==len(raw),'incomplete canonical stdout write')
    sys.stdout.buffer.flush()'''
source=source.replace(marker,replacement)
out=C/'hol_stage2_artifact_observer_cli_v1.py'
with out.open('x')as stream:stream.write(source)
print(hashlib.sha256(out.read_bytes()).hexdigest())
