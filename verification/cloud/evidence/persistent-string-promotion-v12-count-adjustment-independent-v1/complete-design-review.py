import ast,hashlib,json,pathlib,datetime
R=pathlib.Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';O=E/'persistent-string-promotion-v12-count-adjustment-independent-v1';P=E/'pool-copy0-mat7-count-supplemental-source-v1';H=E/'persistent-string-promotion-recovery-gate-source-v12/routes'
checked={};checks=[]
def ck(x,s):
 if not x:raise AssertionError(s)
 checks.append(s)
def rd(p,h=None):
 p=pathlib.Path(p);ck(p.is_file() and not p.is_symlink() and p.stat().st_size<=16*2**20,'bounded finite source/metadata:'+str(p));b=p.read_bytes();d=hashlib.sha256(b).hexdigest()
 if h:ck(d==h,'SHA:'+str(p))
 checked[str(p)]=d;return b
def js(p,h=None):return json.loads(rd(p,h))
def write(p,o):
 with p.open('x') as f:json.dump(o,f,sort_keys=True,indent=2);f.write('\n')
helper=js(O/'helper-results.json','dc35b697eae927d9b9a189eb7023cb2de6166503487511d8f4b6bfeae3185d77');ck(helper['passed'] is True,'independent helper passed')
for p,h in helper['checked_files'].items():rd(p,h)
manifest=js(P/'manifest.json','75f49cb64e19b6528741a92176af4c27f628b906dd53d666ac9e8f5ee84059e9');js(P/'freeze.json','a368203765352050809432edb1ccab04bfeaee9e130398823b697c178c00f30d')
for p,h in manifest['checked_files'].items():rd(p,h)
obs=js(P/'observations.json','652c3144fbe6fd64ce53a50d33fda41c3ff7d3bfc4693a0e22193fc2453c98cf');mat=js(P/'results.json')
ck(mat['checks_passed']==33 and mat['final_mat7_source_reviewed'] is False,'33 MAT pure checks/design-only')
returns=[x for x in obs['exact_tool_calls'] if isinstance(x.get('tool_result'),dict) and x['tool_result'].get('chunk_id')=='387e85'];ck(len(returns)==1 and returns[0]['tool_result']['exit_code']==0,'exact MAT checks dispatch/return retained')
base=rd(E/'persistent-string-promotion-boundary-builder-source-v6/materialize_boundary.py','ad1f2a7f47a02e1a6823122e16c463c037ca4bc730fd9c91b0ef1138e47f25cd').decode();node=next(n for n in ast.parse(base).body if isinstance(n,ast.ClassDef) and n.name=='Memory');old=ast.get_source_segment(base,node);new=rd(P/'Memory.proposed.py','9bf7de85fcb53d4952925890f73727d4d476e20471be0722a6a293b2ad467192').decode()
ck(rd(P/'Memory.original.py','f92cd070008c3b9947d55c35fc6f355ce48749667c75838634908c870aae9456').decode()==old,'MAT before exact AST source segment')
ck(old.count('8192')==2 and old.replace('8192','16384')==new,'MAT after only exact two constants')
for suffix in ('before','proposed'):
 s=rd(O/('helper-Inputs-'+suffix+'.py.txt')).decode();tree=ast.parse(s);segment=ast.get_source_segment(s,tree.body[0]);name='Inputs.original.py'if suffix=='before'else'Inputs.proposed.py'
 with (O/name).open('x') as f:f.write(segment)
 rd(O/name)
census=js(H/'conservative-input-count-census.json','6986c1499e396e4daff7843f6e0ca5a51bf963194327598591655f77ec186239');dispatch=js(H/'conservative-input-count-census-dispatch.json','71d82780a2317f106586802faba3f9f39466e6ea3ff62f845cacf725eccf31ed');rd(H/'capture-count-census.py','ef2dcd6f22dbed73bb9cb0555a1df244a98fa9aea9afcfc21738d42ce09fc5c8')
independent=js(O/'declared-union.json');ck(census['declared_digest_variants']==independent['digest_variants'],'author full union agrees independent reconstructed map')
ck(census['distinct_path_count']==12274 and census['conflicting_path_count']==0,'independent declaration count and no conflicts')
stats=census['declared_paths_stat_only'];ck(set(stats)==set(independent['digest_variants']),'author stat scope exactly declared union')
ck(all(set(v)=={'kind','stat_bytes'} and v['kind']=='regular_file' and type(v['stat_bytes'])is int and v['stat_bytes']>=0 for v in stats.values()),'author stat rows primitive regular-file sizes')
total=sum(v['stat_bytes'] for v in stats.values());largest=max(v['stat_bytes']for v in stats.values());ck(total==census['stat_regular_file_byte_sum']==1877373992,'author stat sum independently recomputed')
ck(total<2*2**30 and largest<=256*2**20,'historical stat-only metadata within unchanged byte ceilings')
ck(dispatch['tool_result']['chunk_id']=='ddc313' and dispatch['tool_result']['exit_code']==0 and json.loads(dispatch['tool_result']['output'])['sha256']==checked[str(H/'conservative-input-count-census.json')],'author exact census dispatch return bound')
ck(census['payload_bytes_read_or_hashed'] is False and census['physical_byte_feasibility_established'] is False and census['final_v12_source_and_review_additions_included'] is False,'stat census not physical/full-closure admission')
out={'schema':'persistent_string_promotion_v12_count_design_combined_checks_v1','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'passed':True,'checks':checks,'checks_count':len(checks),'helper_checks':helper['checks_count'],'mat_checks':33,'checked_files':checked,'declared_paths':12274,'declared_conflicts':0,'author_stat_byte_sum':total,'author_stat_largest_file_bytes':largest,'historical_stat_nominal_byte_headroom':2*2**30-total,'own_declared_payload_stat_or_read_performed':False,'author_declared_payload_stat_performed':True,'author_declared_payload_read_performed':False,'documentation_limitation':'The frozen author census source docstring says no stat, but its body performs lstat and its record explicitly reports stat-only observation. Review follows actual code/record; no payload bytes were read.','final_source_review_and_runtime_admission':False,'proof_acceptance':False,'full_port_complete':False}
write(O/'combined-checks.json',out)
print(json.dumps({'passed':True,'checks':len(checks),'helper_checks':helper['checks_count'],'mat_checks':33,'stat_bytes':total,'stat_largest_file_bytes':largest,'combined_sha256':hashlib.sha256((O/'combined-checks.json').read_bytes()).hexdigest(),'helper_slice_sha256':checked[str(O/'Inputs.proposed.py')]}))
