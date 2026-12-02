"""Reconstruct inlined HOL source as text; no OCaml execution or compilation."""
from pathlib import Path
import hashlib
import json
import re
import subprocess
import tarfile
import io

R = Path('/work/port')
L = R/'verification/logs'
H = Path('/usr/share/hol-light')
sha = lambda p: hashlib.sha256(Path(p).read_bytes()).hexdigest()
output = []
loaded = set()
sources = {}

def resolve(name):
    if name.startswith('$/'):
        name = name[2:]
    p = Path(name)
    if not p.is_absolute():
        p = H/p
    p = p.resolve()
    assert p.is_relative_to(H)
    assert p.is_file(), str(p)
    return p

def directive(line):
    s = line.strip()
    for fn in ['loadt','loads','needs']:
        if not s.startswith(fn):
            continue
        rest = s[len(fn):].strip()
        if not rest.startswith('"'):
            continue
        end = rest.find('"',1)
        assert end >= 0
        name = rest[1:end]
        rest = rest[end+1:].strip()
        if rest.startswith(';;'):
            return fn,name,rest[2:]
    return None

def inline(p):
    data = p.read_bytes()
    sources[str(p)] = dict(sha256=sha(p),md5=hashlib.md5(data).hexdigest(),bytes=len(data))
    output.extend([f'(* {p} *)\n', f'#1 "{p}"\n'])
    for idx,line in enumerate(data.decode().splitlines()):
        cmd = directive(line)
        if cmd:
            fn,name,tail = cmd
            if fn=='loads' and name=='update_database.ml':
                continue
            q=resolve(name)
            fid=(q.name,hashlib.md5(q.read_bytes()).digest())
            if fn!='needs' or fid not in loaded:
                inline(q)
            output.extend([f'#{idx+1} "{p}"\n',tail+'\n',f'#{idx+2} "{p}"\n'])
        else:
            output.append(line+'\n')
    digest=hashlib.md5(data).digest()
    numbers='; '.join(str(x) for x in digest)
    output.extend(['(* update digest *)\n','loaded_files := \n',
        f'  let digest_bytes = [|{numbers}|] in\n',
        '  let digest = Bytes.init (Array.length digest_bytes) (fun i -> Char.chr digest_bytes.(i)) in\n',
        f'  ("{p.name}", Bytes.to_string digest)::!loaded_files;;\n\n'])
    loaded.add((p.name,digest))

inline(H/'hol_fast_src.ml')
reconstructed=''.join(output).encode()
original=(H/'hol_fast_inlined.ml').read_bytes()
assert reconstructed == original, ('text correspondence failed',len(reconstructed),len(original))
package_sums=Path('/var/lib/dpkg/info/hol-light.md5sums')
md5s={line.split(None,1)[1]:line.split(None,1)[0] for line in package_sums.read_text().splitlines()}
for p in [H/'hol_loader.ml',H/'inline_load.ml',H/'bignum_zarith.ml']:
    data=p.read_bytes()
    sources[str(p)]=dict(sha256=sha(p),md5=hashlib.md5(data).hexdigest(),bytes=len(data))
for p,e in sources.items():
    expected=md5s.get(p.lstrip('/'))
    e['package_md5']=expected
    e['package_md5_matches']=e['md5']==expected if expected else None
    if expected:
        assert e['package_md5_matches'],p
package=subprocess.check_output(['dpkg-query','-W','-f=${Package} ${Version} ${Status}',
                                  'hol-light'],text=True)
recipe=R/'hol-light/verify.sh'
text=recipe.read_text()
match=re.search(r"cat << 'EOF' > hol_fast_src.ml\n(.*?)\nEOF",text,re.S)
assert match and (match.group(1)+'\n').encode()==(H/'hol_fast_src.ml').read_bytes()
tar=Path('/tmp/conleche-native-hol-core-sources-v1.tar')
assert not tar.exists()
with tarfile.open(tar,'x') as tf:
    for filename,e in sources.items():
        p=Path(filename);data=p.read_bytes();assert sha(p)==e['sha256']
        ti=tarfile.TarInfo(filename.lstrip('/'));ti.size=len(data);ti.mode=0o644
        tf.addfile(ti,io.BytesIO(data))
report=dict(status='source_provenance_and_text_correspondence_only',
    package=package, package_manifest=str(package_sums),package_manifest_sha256=sha(package_sums),
    source_count=len(sources),sources=sources,
    generated_entry_matches_repository_recipe=True,recipe=str(recipe),recipe_sha256=sha(recipe),
    inlined_source_sha256=sha(H/'hol_fast_inlined.ml'),
    python_text_reconstruction_sha256=hashlib.sha256(reconstructed).hexdigest(),
    inlined_source_exact_text_match=True,source_archive=str(tar),source_archive_sha256=sha(tar),
    kernel_source=str(H/'fusion.ml'),kernel_source_sha256=sha(H/'fusion.ml'),
    no_ocaml_execution_or_compilation=True,
    trust_boundary='Installed Debian HOL Light package plus its recorded source '
      'manifest and OCaml compiler/runtime are explicit trusted inputs. Package '
      'manifest verification is local provenance, not an independently fetched '
      'upstream Git authentication. Existing core CMOs are newly pinned snapshots; '
      'this text check does not prove compiler output correspondence or old-kernel '
      'implementation identity. New native kernel will be a distinct artifact.',
    next_audit='A separately reviewed minimal driver should inspect exactly '
      'ETA_AX, SELECT_AX and INFINITY_AX, check closed identity/reflexivity proof '
      'construction through Hol_fast, then reach the unchanged quit-only loop. '
      'All new compiled driver imports must match the original Linux interfaces.')
p=L/'hol-native-core-source-provenance-v1.json'
assert not p.exists();p.write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps(dict(path=str(p),sha256=sha(p),source_count=len(sources),
    packaged_sources=sum(e['package_md5_matches'] is True for e in sources.values()),
    unmanifested_sources=[p for p,e in sources.items() if e['package_md5'] is None],
    exact_inlined_text=True,source_archive_sha256=sha(tar))))
