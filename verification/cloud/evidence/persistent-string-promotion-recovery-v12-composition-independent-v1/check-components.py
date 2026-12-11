"""Frozen V12 source composition only; no source entrypoint is invoked."""
import ast,copy,datetime,hashlib,json,pathlib,stat
R=pathlib.Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';H=E/'persistent-string-promotion-recovery-gate-source-v12';O=E/'persistent-string-promotion-recovery-v12-composition-independent-v1';M=E/'persistent-string-promotion-boundary-builder-source-v7'
checked={};checks=[]
def ck(x,s):
 if not x:raise AssertionError(s)
 checks.append(s)
def read(p,h=None):
 p=pathlib.Path(p);a=p.lstat();ck(stat.S_ISREG(a.st_mode)and a.st_size<=16*2**20,'bounded source/metadata:'+str(p));b=p.read_bytes();z=p.lstat();ck((a.st_dev,a.st_ino,a.st_size,a.st_mtime_ns,a.st_ctime_ns)==(z.st_dev,z.st_ino,z.st_size,z.st_mtime_ns,z.st_ctime_ns),'stable source:'+str(p));d=hashlib.sha256(b).hexdigest()
 if h:ck(d==h,'source hash:'+str(p))
 if str(p)in checked:ck(checked[str(p)]==d,'repeated source hash:'+str(p))
 checked[str(p)]=d;return b
def js(p,h=None):return json.loads(read(p,h))
def descriptor(d):return js(d['path'],d['sha256'])
def defs(s):
 ns=[n for n in ast.parse(s).body if isinstance(n,(ast.FunctionDef,ast.ClassDef))];ck(len(ns)==len({n.name for n in ns}),'unique top definitions');return {n.name:ast.get_source_segment(s,n)for n in ns}
def assigns(s):return {ast.unparse(n.targets[0]):ast.dump(n,include_attributes=False)for n in ast.parse(s).body if isinstance(n,ast.Assign)}
def changed(a,b,allowed):
 x=defs(a);y=defs(b);ck(set(x)<=set(y),'no removed definitions');actual={k for k in x if x[k]!=y[k]};ck(actual==set(allowed),'exact changed definitions:'+str(sorted(actual)))
 for k in x.keys()-actual:ck(x[k]==y[k],'definition conserved:'+k)
 return x,y
def write(p,o):
 with p.open('x')as f:json.dump(o,f,indent=2,sort_keys=True);f.write('\n')
freeze=js(H/'freeze.json','ba41a8fd98c0cf8eb15620cca8f8be31e778c6d90034a31578b37396821bc45b');manifest=descriptor(freeze['manifest'])
ck(manifest['file_count']==38 and len(manifest['files'])==38,'38 frozen source/metafile pins')
for p,h in manifest['files'].items():ck(len(read(p,h))==manifest['file_sizes'][p],'author file size:'+p)
ck(sum(manifest['file_sizes'].values())==manifest['total_bytes']==1654602,'combined frozen byte sum')
sources={k:read(v['path'],v['sha256']).decode()for k,v in freeze['sources'].items()if k!='plan'};plan=descriptor(freeze['sources']['plan'])
ck(manifest['declared_physical_source_inputs']==plan['source_inputs']and len(plan['source_inputs'])==834,'834 source-only input map exact')
for p,h in plan['source_inputs'].items():
 q=pathlib.Path(p);ck(q.is_relative_to(R)or q.parent==pathlib.Path('/workspace/.proof-native/linux-generated')and q.suffix=='.v','closed source input domain:'+p);ck(q.suffix in('.v','.py','.json','.md','.txt'),'source/metadata extension:'+p);read(p,h)
design=js(C/'persistent-string-promotion-v12-count-adjustment-independent-design-review-v1.json','8e39453415c1c902a895ad9daa618c7d057d1b294d71e7fb4cc2a22b9b1cebdc');ck(design['count_adjustment_design_review_passed']is True and design['final_v12_mat7_source_review_passed']is False,'historical design remains proposed-only')
helper=sources['helper'];migration=sources['migration'];guard=sources['guard'];outer=sources['outer'];mat=read(freeze['materializer_draft']['path'],freeze['materializer_draft']['sha256']).decode()
oldhelper=read(E/'persistent-string-promotion-recovery-gate-source-v11/recovery_operational_v11.py','df8bb6ce5aeab71a49c9ce675f7655a7e1bf6d791cb016cecddc7298585d56b1').decode()
changed(oldhelper,helper,{'Inputs','v10_historical_checked_map','later_history','validate'})
ck(assigns(oldhelper).items()<=assigns(helper).items(),'all old helper assignments conserved')
helper_slice=defs(helper)['Inputs'].encode();ck(hashlib.sha256(helper_slice).hexdigest()=='33c911be02b81f3fddd44e2e378bdeb5d30ad7778895519ce99a401b48804f23','FINAL Inputs exact reviewed16384 class')
mat_slice=defs(mat)['Memory'].encode();ck(hashlib.sha256(mat_slice).hexdigest()=='9bf7de85fcb53d4952925890f73727d4d476e20471be0722a6a293b2ad467192','FINAL MAT draft Memory exact reviewed count/history class')
oldmig=read(E/'persistent-string-promotion-recovery-gate-source-v11/source_migration.py','acd8f18fc7a561196bc0b4eec6b6198732d0200230f62afc998695c94ff7417f').decode()
ck(migration.startswith(oldmig),'entire frozen V11 migration prefix byte-conserved');a,b=changed(oldmig,migration,set());ck(len(a)==15 and len(b)==24,'15 old and9 added migration definitions')
for name,s in [('guard',guard),('outer',outer)]:
 ck(s.count(migration)==1,'exact full migration bytes embedded once:'+name)
 md=defs(migration);sd=defs(s)
 for n,t in md.items():ck(sd[n]==t,'embedded migration definition:'+name+':'+n)
 ck(assigns(migration).items()<=assigns(s).items(),'embedded migration assignment agreement:'+name)
oldguard=read(E/'run-persistent-string-promotion-guard-v11.py','582ff6cf0e2640a768235bcdf5d9d195dd2ade43137f37b171c7c50737aa58ea').decode();changed(oldguard,guard,{'v7_source_authority','main_v7'})
oldouter=read(E/'launch-persistent-string-promotion-actual-v11.py','f9cf4cf01a45b497a28a1de88deb114c8fd54e7895e44c3c75fe40c8ad266152').decode();changed(oldouter,outer,{'preflight_v7','main_v7'})
oldmat=read(E/'persistent-string-promotion-boundary-builder-source-v6/materialize_boundary.py','ad1f2a7f47a02e1a6823122e16c463c037ca4bc730fd9c91b0ef1138e47f25cd').decode();changed(oldmat,mat,{'Memory','retained_pure_functions','source_closure','prepare'})
for before,after,expected in [(oldguard,guard,{'V7_PLAN','V7_PLAN_SHA','V7_OUTER','V7_OUTER_SHA','V7_REVIEW','V7_MODULES'}),(oldouter,outer,{'V7_PLAN','V7_PLAN_SHA'}),(oldmat,mat,{'OUTPUT','SOURCES'})]:
 a=assigns(before);b=assigns(after);ck(set(a)<=set(b),'no old assignment removed');ck({k for k in a if a[k]!=b[k]}==expected,'closed changed global assignments:'+str(sorted(expected)))
gt=defs(guard)['main_v7'];ot=defs(outer)['preflight_v7'];mt=defs(mat)['prepare'];mc=defs(mat)['source_closure']
ck("V12PoolHistoricalSourceView(probe,'bound',new_pool_provenance)"in gt and "V11PoolHistoricalSourceView(historical_new_pool,'bound',pool_provenance)"in gt,'guard exact bound nested5167/31b views')
ck('v12_verify_current_recipe(snapshot,v7plan,plan,loop_provenance,pool_provenance,new_pool_provenance)'in ot,'outer exact six-argument current recipe interface')
ck("legacy['v12_verify_current_recipe'](snapshot,plan,base,loop_provenance,pool_provenance,new_pool_provenance)"in mt and "source_closure(memory,plan,guard,loop_provenance,pool_provenance,new_pool_provenance)"in mt,'MAT exact matching six-argument interfaces')
ck("guard['V12PoolHistoricalSourceView'](memory,'bound',new_pool_provenance)"in mc,'MAT bound nested5167 interface')
ck("history={'schema':'persistent_string_promotion_post_disposition_history_v12'"in mt and "history['schema']=='persistent_string_promotion_post_disposition_history_v12'"in defs(helper)['later_history'],'MAT/helper runtime history schema match')
ck("legacy['v11_pool_provenance']=legacy['v12_prior_pool_provenance']"in defs(helper)['later_history']and "legacy['v11_pool_provenance']=legacy['v12_prior_pool_provenance']"in defs(helper)['validate'],'historical callback maps consistently')
ck('len(proposed)<=16384 and sum(proposed.values())<=2*1024**3'in guard,'guard16384/2GiB unchanged')
ck('memory[\'effective_headroom_bytes\']>=11*1024**3'in ot and 'value>=4*1024**3'in ot and '0<=age<=120'in ot,'runtime headroom/disk/gate-age unchanged')
ck(plan['schema']=='persistent_string_promotion_recovery_source_plan_v12'and plan['source_root_review_schema']=='persistent_string_promotion_recovery_root_source_review_v12','concrete plan/root review interface')
for k,n in [('expected_reuse',577),('expected_fresh',117),('source_modules',694),('import_edges',6675)]:ck(type(plan[k])is int and plan[k]==n,'fixed closure count:'+k)
ck(len(plan['actual_anchors'])==18 and all(x is None for x in plan['actual_anchors'].values()),'18 source plan anchors remain null')
for k in ('execution_authorization','compiler_launch_authorized','proof_acceptance','full_port_complete','ready'):ck(plan[k]is False,'inert plan flag:'+k)
recipe=descriptor(plan['current_recipe']);ck(plan['current_recipe']==plan['recipe'],'single V7 recipe selected');ck(len(recipe['actual_anchors'])==11 and all(x is None for x in recipe['actual_anchors'].values()),'11 historical recipe anchors remain null')
newplan=descriptor(recipe['plan']);newpins=descriptor(recipe['pins']);oldplan=js(C/'persistent-string-promotion-linux-dependencies-v6.json','6af111ba39961a98a347bcfaa86c7795d48ab4f3cbacdf95f9dd3e2e73d1b1f9');oldpins=js(C/'persistent-string-promotion-linux-source-pins-v6.json','91599ccf9b8d00652b937ea8dbd6ff0812f7c57da22f9dda2b896d40922518d6')
expected=copy.deepcopy(oldplan);expected['modules']['AguaLArenaPoolCopy0']['sha256']='809b35b51e020483aad9ac3974c2cc761ea264c09a866a567f3e13945f9c0617';expectedpins=dict(oldpins);expectedpins['AguaLArenaPoolCopy0']=expected['modules']['AguaLArenaPoolCopy0']['sha256'];ck(newplan==expected and newpins==expectedpins,'exact sole canonical Pool809b delta')
for name,row in newplan['modules'].items():ck(checked[str(R/row['path'])]==row['sha256']==newpins[name],'actual current694 source hash:'+name)
ck(len(newpins)==694 and sum(len(v['imports'])for v in newplan['modules'].values())==6675,'694/6675 current declaration closure')
template=descriptor(freeze['guard_template']);oldtemplate=js(E/'persistent-string-promotion-recovery-gate-source-v11/guard-command-template.json','9ba19598bf58b01a1821e2e7848db6d96f6cdd03a782589e48074c811920ed1b');argv=template['argv']
ck(len(argv)==9 and argv[:5]==oldtemplate['argv'][:5]and argv[8]is None and argv[5:7]==[freeze['sources']['guard']['path'],freeze['sources']['guard']['sha256']],'unchanged exact9 argv loader; final guard only')
ck(argv[7]==str(E/'persistent-string-promotion-boundary-bindings-v7/root-one-shot-gate.json')and template['outer']==freeze['sources']['outer']and template['guard']==freeze['sources']['guard'],'future gate path and exact source descriptors')
tree=ast.parse(mat);source_node=next(n for n in tree.body if isinstance(n,ast.Assign)and isinstance(n.targets[0],ast.Name)and n.targets[0].id=='SOURCES');bindings=ast.literal_eval(source_node.value)
ck([k for k,v in bindings.items()if v[1]is None]==['source_root','source_peer'],'only two draft source-review pins unresolved')
for k in ('plan','guard','outer','helper','source_migration'):
 v=freeze['sources']['migration'if k=='source_migration'else k];ck(bindings[k]==(v['path'],v['sha256']),'MAT source interface descriptor:'+k)
for k,(p,h)in bindings.items():
 if h is not None:read(p,h)
prepare=next(n for n in tree.body if isinstance(n,ast.FunctionDef)and n.name=='prepare');ck(isinstance(prepare.body[0],ast.For)and ast.unparse(prepare.body[0].iter)=="('source_root', 'source_peer')",'prepare validates both review descriptors before Memory')
finalizer=read(freeze['materializer_finalizer']['path'],freeze['materializer_finalizer']['sha256']).decode()
for phrase in ("{'source_root','source_peer'}","ast.dump(old)==ast.dump(new)","record['checked_files'].get(str(DRAFT))==DRAFT_SHA","('plan','guard','outer','helper','source_migration')","with p.open('x')"):
 ck(phrase in finalizer,'finalizer exact two-pin/source-closure/exclusive restriction:'+phrase)
for p,h in [(H/'routes/revision2/source-manifest.json','3aa7da66534036d036babcaf82215b6927b33156afc01461e9c49b565fd2eb4b'),(H/'migration/component-manifest.json','12b07926239c9ae98b6a7968f0ca573cf427a1d67f47b9c9e26a19e32c14d8b0'),(H/'migration-independent-v1/manifest.json','7f7d9617a8b0b428ba8b647568406ffef874625aa779a032eb9bef0b70a96d48')]:
 packet=js(p,h);maps=packet.get('files',packet.get('checked_files',{}));ck(bool(maps),'nonempty component finite manifest')
 for q,v in maps.items():read(q,v['sha256']if isinstance(v,dict)else v)
mr=js(H/'migration-independent-v1/review.json','a05ae4fdfea7aec8abdb5b2887ba97ef52d0ca38347b56b212cf1741ef0b9332');ck(mr['source_review_passed']is True and mr['blocking_findings']==[],'supplemental frozen migration review passed')
write(O/'component-results.json',{'schema':'promotion_v12_independent_concrete_component_checks_v1','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'passed':True,'checks':checks,'checks_count':len(checks),'checked_files':checked,'concrete_inputs_slice_verified':True,'concrete_mat_draft_memory_slice_verified':True,'current_source_hashes_verified':694,'complete_source_inputs_verified':834,'runtime_entrypoint_called':False,'physical_runtime_payload_read':False,'final_mat_review_pins_present':False,'downstream_capture_driver_writer_post_successors_reviewed':False,'proof_acceptance':False,'full_port_complete':False})
print(json.dumps({'passed':True,'checks':len(checks),'checked_files':len(checked),'result_sha256':hashlib.sha256((O/'component-results.json').read_bytes()).hexdigest()}))
