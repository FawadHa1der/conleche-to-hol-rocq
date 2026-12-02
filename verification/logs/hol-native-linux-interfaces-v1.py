"""Pin original Linux interfaces for a future isolated native driver compile."""
from pathlib import Path
import hashlib,json,re,subprocess,tarfile,io
R=Path('/work/port');L=R/'verification/logs'
O=Path('/usr/lib/aarch64-linux-gnu/ocaml/5.4.1')
H=Path('/usr/share/hol-light')
Z=Path(subprocess.check_output(['ocamlfind','query','zarith'],text=True).strip())
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
native=L/'hol-native-compatibility-inventory-v3.json'
assert sha(native)=='63c3d7b4093944a37ead72accb763eed72234c0ffdaaa462b9934281afdace3e'
expected={x['unit']:x['kernel_crc'] for x in json.loads(native.read_text())['kernel_native_interface_comparisons']}
kernel=subprocess.check_output(['ocamlobjinfo','/tmp/conleche-field-debug/kernel'],text=True)
pat=re.compile(r'^\s+([0-9a-f]{32})\s+(\S+)\s*$',re.M)
kernel_crcs={n:c for c,n in pat.findall(kernel)}
for n in ['Bignum','Hol_loader','Hol_fast']:
    expected[n]=kernel_crcs[n]
found={}
paths=list(O.glob('*.cmi'))+list((O/'unix').glob('*.cmi'))+list((O/'dynlink').glob('*.cmi'))+list(Z.glob('*.cmi'))+[H/'bignum.cmi',H/'hol_loader.cmi',H/'hol_fast.cmi']
for p in paths:
    text=subprocess.check_output(['ocamlobjinfo',str(p)],text=True)
    unit=re.search(r'^Unit name: (\S+)$',text,re.M).group(1)
    if unit not in expected:continue
    imported={n:c for c,n in pat.findall(text)}
    assert imported[unit]==expected[unit],(unit,imported[unit],expected[unit])
    assert unit not in found
    found[unit]=dict(path=str(p),sha256=sha(p),self_crc=imported[unit],imports=imported)
assert set(found)==set(expected),sorted(set(expected)-set(found))
for n,e in found.items():
    for dep,crc in e['imports'].items():
        if dep in kernel_crcs:assert kernel_crcs[dep]==crc,(n,dep)
tar=Path('/tmp/conleche-native-linux-interfaces-v1.tar');assert not tar.exists()
with tarfile.open(tar,'x') as t:
    for n,e in found.items():
        p=Path(e['path']);b=p.read_bytes();assert sha(p)==e['sha256']
        ti=tarfile.TarInfo(e['path'].lstrip('/'));ti.size=len(b);ti.mode=0o644
        t.addfile(ti,io.BytesIO(b))
d=dict(status='original_interfaces_preserved_no_compile',interfaces=found,
    expected_count=len(expected),all_self_and_shared_import_crcs_match_original_kernel=True,
    archive=str(tar),archive_sha256=sha(tar),
    scope='Only these original Linux interfaces may be searched by the proposed '
          'plain OCaml audit driver compile; native default interfaces are excluded.')
p=L/'hol-native-linux-interfaces-v1.json';assert not p.exists();p.write_text(json.dumps(d,indent=2)+'\n')
print(json.dumps(dict(path=str(p),sha256=sha(p),interfaces=len(found),archive_sha256=sha(tar))))
