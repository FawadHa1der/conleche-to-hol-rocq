from pathlib import Path
import json,hashlib,subprocess,tarfile,io
S=Path('/tmp/hol-native-checked-parts56-selection-v1.json');d=json.loads(S.read_text());assert hashlib.sha256(S.read_bytes()).hexdigest()=='0e9b817b13f1498e4a5dbea58f5734803526faf937eb478c7b27623d6ca6a817';R=Path('/work/port');sha=lambda b:hashlib.sha256(b).hexdigest();files={};entries=[]
for row in d['records']:
 paths={'.ml':Path(row['source']),'.cmo':Path(row['object']),'.cmi':Path(row['interface'])};expected={'.ml':row['source_sha256'],'.cmo':row['object_sha256'],'.cmi':row['interface_sha256']};r=dict(unit=row['unit'],artifacts={})
 for ext,p in paths.items():
  b=p.read_bytes();assert sha(b)==expected[ext],(row['unit'],ext);files[p.name]=b;r['artifacts'][ext]=dict(original=str(p),name=p.name,sha256=sha(b),bytes=len(b))
  if ext in ['.cmo','.cmi']:
   out=subprocess.check_output(['ocamlobjinfo',str(p)],timeout=15);files[p.name+'.objinfo.txt']=out;r['artifacts'][ext]['objinfo_name']=p.name+'.objinfo.txt';r['artifacts'][ext]['objinfo_sha256']=sha(out)
 entries.append(r)
manifest=dict(status='exact168original_artifacts_copied_no_proof_load',selection_sha256=sha(S.read_bytes()),entries=entries,source_order=d['topological_order'],ordered_exports=[e for r in d['records']for e in r['exports']],proof_units=56,proof_artifacts=168,all_parents_untouched=True)
mb=(json.dumps(manifest,indent=2)+'\n').encode();files['snapshot-manifest.json']=mb
out=Path('/tmp/conleche-native-checked-parts56-snapshot-v1.tar')
assert not out.exists()
with tarfile.open(out,'w')as tf:
 for name,b in sorted(files.items()):
  info=tarfile.TarInfo(name);info.size=len(b);info.mode=0o644;info.mtime=0;tf.addfile(info,io.BytesIO(b))
print(json.dumps(dict(tar=str(out),tar_sha256=sha(out.read_bytes()),manifest_sha256=sha(mb),files=len(files),bytes=sum(len(b)for b in files.values()))))
