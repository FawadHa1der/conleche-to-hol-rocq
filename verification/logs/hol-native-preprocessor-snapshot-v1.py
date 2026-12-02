"""Read and snapshot original preprocessor inputs; never execute Camlp5."""
from pathlib import Path
import hashlib,json,re,subprocess,tarfile,io
R=Path('/work/port');L=R/'verification/logs'
C=Path('/usr/lib/aarch64-linux-gnu/ocaml/5.4.1/camlp5')
O=C.parent;H=Path('/usr/share/hol-light')
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
paths=[Path('/usr/bin/camlp5r'),C/'pa_lexer.cmo',C/'pa_extend.cmo',C/'q_MLast.cmo',H/'pa_j.cmo']
runtime=L/'hol-native-camlp5-metadata-v1.json'
assert sha(runtime)=='c60f924741253c4877b8ddb7e09db5038a4f43b3264b76cdad3049429db0c934'
kr=json.loads(runtime.read_text());pat=re.compile(r'^\s+([0-9a-f]{32})\s+(\S+)\s*$',re.M)
available={n:h for h,n in pat.findall(kr['objinfo'])}
loaded=set(re.findall(r"compilation unit `([^']+)'",kr['objinfo']))
files={};checks=[]
for p in paths:
    data=p.read_bytes();obj=subprocess.check_output(['ocamlobjinfo',str(p)],text=True)
    if p.suffix=='.cmo':
        unit=re.search(r'^Unit name: (\S+)$',obj,re.M).group(1)
        imports={n:h for h,n in pat.findall(obj)}
        required=set(obj.split('Required globals:',1)[1].split('Uses unsafe features:',1)[0].split())
        assert required<=loaded,(unit,sorted(required-loaded))
        for dep,h in imports.items():
            if dep in available:assert available[dep]==h,(unit,dep)
        checks.append(dict(unit=unit,required_globals=sorted(required),imports=imports))
        available[unit]=imports[unit];loaded.add(unit)
    package=subprocess.check_output(['dpkg-query','-S',str(p)],text=True).split(': ',1)[0]
    sums=Path('/var/lib/dpkg/info')/(package+'.md5sums')
    expected=dict((s.split(None,1)[1],s.split(None,1)[0]) for s in sums.read_text().splitlines()).get(str(p).lstrip('/'))
    assert expected and hashlib.md5(data).hexdigest()==expected,(p,expected)
    files[str(p)]=dict(sha256=sha(p),bytes=len(data),package=package,
        package_md5_matches=True,package_md5_manifest_sha256=sha(sums),objinfo=obj)
stub=O/'stublibs/dllpcre2_stubs.so'
symbols=subprocess.check_output(['nm','-D','--defined-only',str(stub)],text=True)
expected_symbols=sorted({s.split()[-1] for s in symbols.splitlines() if s.strip()})
tar=Path('/tmp/conleche-native-preprocessor-v1.tar');assert not tar.exists()
with tarfile.open(tar,'x') as t:
    for filename,e in files.items():
        b=Path(filename).read_bytes();assert sha(filename)==e['sha256']
        ti=tarfile.TarInfo(filename.lstrip('/'));ti.size=len(b);ti.mode=0o644;t.addfile(ti,io.BytesIO(b))
d=dict(status='metadata_only_original_preprocessor_snapshot',files=files,
    extension_load_order=[str(p) for p in paths[1:]],extension_checks=checks,
    original_pcre2_stub=str(stub),original_pcre2_stub_sha256=sha(stub),
    expected_pcre2_export_symbols=expected_symbols,
    archive=str(tar),archive_sha256=sha(tar),
    runtime_metadata_sha256=sha(runtime),no_preprocessor_or_compiler_executed=True)
p=L/'hol-native-preprocessor-snapshot-v1.json';assert not p.exists();p.write_text(json.dumps(d,indent=2)+'\n')
print(json.dumps(dict(path=str(p),sha256=sha(p),files=len(files),pcre2_exports=len(expected_symbols),archive_sha256=sha(tar))))
