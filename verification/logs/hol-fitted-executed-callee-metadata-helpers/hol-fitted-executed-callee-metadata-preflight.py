from pathlib import Path
import json,hashlib,re,time,os,signal,datetime,subprocess
r=Path('/work/port');b=Path('/tmp/conleche-field-debug');d=Path('/tmp/conleche-fitted-executed-callee-metadata-debug');sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
entries=json.loads(Path('/tmp/hol-fitted-executed-callee-metadata-compiled.json').read_text());boot=r/'verification/logs/hol-decoder-ordinary-warm-checkpoint.json';bootstrap=json.loads(boot.read_text());loaded=set(bootstrap['baseline_units']);exports={};objects=[]
prerequisites=[]
assert Path('/proc/'+str(bootstrap['parent_pid'])+'/status').exists(),'Retained history parent is not live'
assert sha(boot)=='1abb8f0b1d3c96b4a44f593072ae35ba72ac19cbc1231b74206f2f35387485a5'
saved=bootstrap['parent_identity'];proc=Path('/proc')/str(bootstrap['parent_pid']);stat=(proc/'stat').read_text().rsplit(')',1)[1].split()
assert int(stat[19])==saved['start_ticks']
assert (proc/'cmdline').read_bytes().replace(bytes([0]),b' ').decode()==saved['command']
assert sha(r/bootstrap['parent_identity_receipt'])==bootstrap['parent_identity_receipt_sha256']
for ext,key in [('.ml','server_source_sha256'),('.cmo','server_object_sha256'),('.cmi','server_interface_sha256')]:assert sha(Path('/tmp/conleche-decoder-ordinary')/('decoder_ordinary_server'+ext))==bootstrap[key]

for e in entries:
 n=e['unit'];src=r/'hol-light'/(n.lower()+'.ml');obj=d/(n.lower()+'.cmo');assert sha(src)==e['source_sha256'];assert sha(obj)==e['files']['.cmo']['sha256'];assert sha(obj.with_suffix('.cmi'))==e['files']['.cmi']['sha256'];assert n not in loaded
 info=subprocess.check_output(['ocamlobjinfo',str(obj)],text=True);assert 'Source_nested_prepared_decoder'not in info
 deps=info.split('Required globals:\n')[1].split('Uses unsafe features:')[0].split();assert set(deps)<=loaded,(n,set(deps)-loaded)
 exports[n]=re.findall(r'"([A-Z][A-Z0-9_]+)"\s*,\s*\1',src.read_text());assert exports[n];objects.append(str(obj));loaded.add(n)
print('PREFLIGHT PASS',len(objects),'objects',len(entries),'fresh units',sum(map(len,exports.values())),'exports; exact Ordinary parent identity')
