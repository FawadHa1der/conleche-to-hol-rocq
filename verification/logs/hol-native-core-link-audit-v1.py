"""Read-only metadata acceptance check. Never links, compiles, loads, or boots HOL."""
from pathlib import Path
import argparse,hashlib,json,re,subprocess,importlib.util
R=Path(__file__).resolve().parents[3];L=R/'port/verification/logs'
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
a=argparse.ArgumentParser();a.add_argument('--manifest-sha256',required=True);args=a.parse_args()
manifest=L/'hol-native-core-link-audit-manifest-v1.json';assert sha(manifest)==args.manifest_sha256
d=json.loads(manifest.read_text())
for p,h in d['pinned_files'].items():assert sha(p)==h,('changed pin',p)
assert sha(d['object_reader'])==d['object_reader_sha256']
spec=importlib.util.spec_from_file_location('read_cmo',d['object_reader']);reader=importlib.util.module_from_spec(spec);spec.loader.exec_module(reader)
B=Path(d['report_directory']);assert not B.exists();B.mkdir()
pat=re.compile(r'^\s+([0-9a-f]{32})\s+(\S+)\s*$',re.M)
def force_flag(s):
 values=re.findall(r'^Force link: (.+)$',s,re.M);assert len(values)==1
 if values[0]=='YES':return True
 if values[0]=='no':return False
 raise ValueError('Unknown Force link spelling: '+values[0])
assert force_flag('Force link: YES\n') is True
assert force_flag('Force link: no\n') is False
try:force_flag('Force link: yes\n')
except ValueError:pass
else:raise AssertionError('regression: lowercase unsupported spelling accepted')
objects=d['archive_paths']+d['implicit_objects']+[x['cmo'] for x in d['fresh_source_outputs']]
units={};infos={};objinfo_artifacts={}
for i,path in enumerate(objects):
 p=Path(path);raw=p.read_bytes();offset=int.from_bytes(raw[12:16],'big');value=reader.Decoder(raw[offset:]).decode()
 decoded=reader.ls(value.fields[0]) if p.suffix=='.cma' else[value]
 text=subprocess.check_output([d['ocamlobjinfo'],str(p)],text=True,timeout=15)
 out=B/(str(i)+'-'+p.name+'.objinfo.txt');out.write_text(text);objinfo_artifacts[str(out)]=sha(out)
 parsed=text.split('Unit name: ')[1:];assert len(parsed)==len(decoded)
 for u,part in zip(decoded,parsed):
  x=reader.unit(u);name=part.splitlines()[0];assert x['name']==name
  assert force_flag(part)==x['force_link'],('descriptor/objinfo force mismatch',name)
  required=part.split('Required globals:',1)[1].split('Uses unsafe features:',1)[0].split()
  assert required==x['required_initializers'],('descriptor/objinfo initializer mismatch',name)
  assert name not in units;x['artifact']=str(p);units[name]=x
  infos[name]={n:h for h,n in pat.findall(part)}
roots={x['unit'] for x in d['fresh_source_outputs']}|{'Stdlib','Std_exit'}
forced={n for n,x in units.items() if x['force_link']}
closure=set();pending=list(roots|forced);edges=[]
while pending:
 n=pending.pop()
 if n in closure:continue
 closure.add(n)
 for dep in sorted(set(units[n]['required_initializers']+units[n]['relocation_get_compunits'])):
  edges.append([n,dep]);pending.append(dep)
expected=dict(d['original_kernel_interface_crcs'])
for x in d['fresh_source_outputs']:
 assert sha(x['source'])==x['source_sha256'] and sha(x['cmo'])==x['cmo_sha256'] and sha(x['cmi'])==x['cmi_sha256']
 if x['unit']=='Native_core_audit':expected[x['unit']]=x['self_crc']
 else:assert expected[x['unit']]==x['self_crc']
for unit in sorted(closure):
 for n,h in infos[unit].items():assert expected[n]==h,('selected CMO self/import mismatch',unit,n,h)
text=subprocess.check_output([d['ocamlobjinfo'],d['kernel']],text=True,timeout=15)
out=B/'kernel.objinfo.txt';out.write_text(text);objinfo_artifacts[str(out)]=sha(out)
actual=set(re.findall(r"compilation unit `([^']+)'",text));assert actual==closure,(sorted(actual-closure),sorted(closure-actual))
imports={n:h for h,n in pat.findall(text)}
for n,h in imports.items():assert expected[n]==h,('kernel self/import mismatch',n,h,expected.get(n))
assert set(actual)<=set(imports)
old=set(d['old_expected_units']);assert old<=closure
added=closure-old;assert added<=forced
for p,h in d['pinned_files'].items():assert sha(p)==h,('changed pin',p)
report=dict(status='read_only_link_metadata_checks_passed_pending_root_review',manifest_sha256=args.manifest_sha256,
 verifier_sha256=sha(__file__),kernel_sha256=sha(d['kernel']),roots=sorted(roots),forced_archive_units=sorted(forced),
 derived_closure=sorted(closure),derived_closure_count=len(closure),linked_unit_set_exact=True,
 kernel_import_crc_count=len(imports),all_kernel_and_selected_object_self_import_crcs_exact=True,
 selected_object_crc_count=sum(len(infos[x]) for x in closure),added_forced_units=sorted(added),
 generic_dependency_edges=edges,all_unit_metadata=units,object_info_sha256=objinfo_artifacts,
 case_sensitive_force_parser_regression_passed=True,raw_descriptor_force_bits_independently_agree=True,
 old_parser_bug='Preserved small-prefix inventory tested lowercase Force link: yes, but the actual tool emits uppercase YES. UnixLabels was therefore omitted from its expected forced closure.',
 compile_link_or_boot_performed=False,original_failed_56unit_gate_preserved=True)
p=L/'hol-native-core-link-audit-result-v1.json';assert not p.exists();p.write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps(dict(status=report['status'],linked_units=len(closure),forced=sorted(forced),added=sorted(added),kernel_import_crcs=len(imports),report_sha256=sha(p))))
