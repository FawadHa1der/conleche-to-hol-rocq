from pathlib import Path
import base64,hashlib,json,subprocess
R=Path('/Users/fawadhaider/code/codex-verification-of-con-leche-holight');L=R/'port/verification/logs';S=L/'hol-native-static-fourth32-selection-v1.json';assert hashlib.sha256(S.read_bytes()).hexdigest()=='91ed03e893c55fccb1fc45a1aa0df3557726051d03a98671ba3c43681b2c9515';d=json.loads(S.read_text());I=R/'.proof-native/hol-restoration-v1/static-fourth32-original-v1';assert not I.exists();expected=[]
for r in d['records']:
 for pathkey,hashkey,ext in [('source','source_sha256','.ml'),('object','object_sha256','.cmo'),('interface','interface_sha256','.cmi')]:expected.append(dict(unit=r['unit'],path=r[pathkey],sha256=r[hashkey],name=r['native_name']+ext))
code="from pathlib import Path\nimport json,hashlib,base64\nexpected="+repr(expected)+"\nrows=[]\nfor row in expected:\n b=Path(row['path']).read_bytes();assert hashlib.sha256(b).hexdigest()==row['sha256'],row['path'];rows.append(dict(row,data=base64.b64encode(b).decode()))\nprint(json.dumps(rows))\n"
r=subprocess.run(['/usr/local/bin/docker','exec','-i','4486e19922cb','python3','-'],input=code,capture_output=True,text=True,timeout=60,check=True);rows=json.loads(r.stdout);assert len(rows)==96
for a,b in zip(rows,expected):assert {k:v for k,v in a.items()if k!='data'}==b and hashlib.sha256(base64.b64decode(a['data'])).hexdigest()==b['sha256']
I.mkdir();records=[];tool=R/'.proof-native/opam/conleche-native/bin/ocamlobjinfo'
for row in rows:
 out=I/row['name'];out.write_bytes(base64.b64decode(row['data']));rec={k:v for k,v in row.items()if k!='data'};rec.update(snapshot=str(out),bytes=out.stat().st_size)
 if out.suffix in ['.cmo','.cmi']:
  text=subprocess.check_output([str(tool),str(out)],text=True,timeout=15);info=Path(str(out)+'.objinfo.txt');info.write_text(text);rec.update(objinfo=str(info),objinfo_sha256=hashlib.sha256(info.read_bytes()).hexdigest())
 records.append(rec)
result=dict(status='exact96_original_artifacts_copied_metadata_only',selection_sha256=hashlib.sha256(S.read_bytes()).hexdigest(),container='4486e19922cb',records=records,files=96,objinfo_files=64,byte_total=sum(x['bytes']for x in records),ocamlobjinfo=str(tool),ocamlobjinfo_sha256=hashlib.sha256(tool.read_bytes()).hexdigest(),snapshot_helper_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),no_compiler_proof_fifo_signal_or_parent_mutation=True)
p=L/'hol-native-static-fourth32-snapshot-v1.json';assert not p.exists();p.write_text(json.dumps(result,indent=2)+'\n');print(json.dumps(dict(manifest=str(p),sha256=hashlib.sha256(p.read_bytes()).hexdigest(),bytes=result['byte_total'],files=96)))
