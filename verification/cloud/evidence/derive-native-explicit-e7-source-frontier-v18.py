"""Bounded E7 source frontier and acquisition proposal; never runtime authority."""
from pathlib import Path
_review_library=Path('/workspace/conleche-to-hol-rocq/verification/cloud/evidence/review-native-explicit-projection-source-v1.py')
__name__='native_explicit_e7_source_projection'
exec(compile(_review_library.read_bytes(),str(_review_library),'exec'),globals())
import zlib
OUT=C/'evidence/native-explicit-e7-source-design-v18'
R=C.parent.parent
TOOL_PREFIX='lean-4.37.0-nightly-2026-10-20-linux'
INVENTORY=C/'evidence/native-toolchain-v1/install-20261203T230454Z-ud4m4adg/conagua-inventory.json.gz'
INV_SHA='085277597d0c720120b81d3876047a82be1f07212e8927134c526f6071f702f4'
AUDIT=C/'evidence/native-explicit-theorem-audit-source-v1'
ROOT_IMPORTS=['ConLeche.MainTheorem','Lean.Elab.Command','Lean.Elab.BuiltinEvalCommand','Lean.Util.CollectAxioms','Lean.Compiler.ImplementedByAttr','Lean.Compiler.ExternAttr','Lean.Compiler.InitAttr','Lean.Compiler.CSimpAttr','Lean.Elab.ComputedFields','Lean.Data.Json.Basic','Lean.Data.Json.Printer']
def decode_inventory(raw):
    z=zlib.decompressobj(16+zlib.MAX_WBITS);value=z.decompress(raw,64*1024**2+1)
    require(len(value)<=64*1024**2 and z.eof and not z.unused_data and not z.unconsumed_tail,'bounded one-member gzip EOF/trailing data')
    return strict(value)
def source_name(relative):
    require(relative.endswith('.lean'),'Lean source leaf')
    return relative.removeprefix('lake/')[:-5].replace('/','.')
def imported(header):return [{'name':'.'.join(i.name),'exported':i.exported,'meta':i.meta,'all':i.all}for i in header.imports]
def run():
    OUT.mkdir(exist_ok=False)
    bind(_review_library,retain=True)
    review=read(C/'native-explicit-projection-root-source-review-v1.json','aae6ff4f6702745589f91aebef5dbc787bdd62aa2183dadf0ff106331ee4e176')
    read(C/'native-explicit-theorem-audit-root-source-review-v1.json','1cfcb5d989db3ec64a6be3e32e88a06be05506b29d39837d8d5ee3f1b9d64032')
    spec=read(C/'native-explicit-theorem-audit-source-spec-v1.json','961ff2200fd21fd41f28518c1e2384b37fdcbcf21f6b30f90c8f7a2ebb0dc527')
    audit_raw=bind(AUDIT/'NativeExplicitAuditV1.lean','4401163bf7ed70bbb8c67779b12904f225a625d70c482171eb3336227efb1570',retain=True)
    old=read(C/'native-explicit-target-projection-source-v1.json','f4da4bd1bf1034304474fbc0c7821b2ea0b673a7b185595e369c2f021c5f7bc2')
    oldmanifest=read(C/'evidence/native-explicit-projection-source-v1/manifest.json','2472b84262681047baa8f6b47c8eb6adf09b10acaa63f01f9a703a15e76b1d42')
    for name,row in oldmanifest['files'].items():bind(C/'evidence/native-explicit-projection-source-v1'/name,row['sha256'],row['bytes'])
    pins=read(C/'evidence/native-explicit-projection-source-v1/input-pins.json')
    controls={n:bind(C/n,old['references'][n]['sha256'],retain=True)for n in ['native_helper_artifact_contract_v2.py','native_helper_semantics_core_v2.py']}
    bindings=read(C/'evidence/native-explicit-projection-source-v1/producer-bindings.json')
    packages={}
    for key,label in [('conagua','con-agua'),('kraken','kraken')]:
        invpath=C/f'evidence/native-staging-v1/{label}-source-inventory.json';inv=read(invpath,pins[str(invpath)]['sha256']);base=C/('evidence/native-explicit-projection-input-capture-v1'if key=='kraken'else'evidence/native-explicit-header-census-v1')
        sources={n:bind(base/f'sources/{key}/{n}',h,retain=True,old=pins[str(base/f'sources/{key}/{n}')])for n,h in inv.items()if n.endswith('.lean')}
        config=bind(base/f'sources/{key}/lakefile.toml',inv['lakefile.toml'],retain=True)
        packages[key]={'root':'SOURCE/'+('con-agua'if key=='conagua'else'con-agua/.lake/packages/Kraken'),'inventory':inv,'config':config,'sources':sources}
    encoded=bind(INVENTORY,INV_SHA,901086,retain=True);inventory=decode_inventory(encoded)
    # This is historical inventory metadata only. Never open an original path.
    installed={};selected_inventory={}
    for key,row in inventory.items():
        prefix=TOOL_PREFIX+'/src/lean/'
        if key.startswith(prefix)and key.endswith('.lean'):
            relative=key[len(prefix):];name=source_name(relative)
            require(name not in installed,'ambiguous source inventory module')
            installed[name]={'inventory_key':key,'relative_source':relative,'sha256':row['sha256'],'bytes':row['size']}
    source_records={};provenance=read(C/'evidence/native-tool-observer-interface-v1/source-acquisition.json','0854f3d3cf6ee1fcf0ba316d12b0190c09499e2d128e869c8cd6166bbd600c84')
    original_roots=set()
    def retain(relative,row):
        name=source_name(relative);expected=installed[name]
        require(row['sha256']==expected['sha256'],'retained distribution source hash')
        raw=bind(R/row['snapshot'],row['sha256'],retain=True)
        if name in source_records:require(source_records[name]['raw']==raw,'duplicate source disagreement');return
        source_records[name]={'raw':raw,'snapshot':str(R/row['snapshot']),**expected}
        original_roots.add(row['original'][:-len(relative)]if 'original'in row else original_key[:-len(relative)])
    for original_key,row in provenance['sources'].items():
        if row['project']=='conagua':retain(row['relative_source'],row)
    for version in range(1,7):
        acquisition=read(AUDIT/f'selected-source-acquisition-v{version}.json')
        require(acquisition['inventory']['sha256']==INV_SHA,'selected source inventory authority')
        for relative,row in acquisition['files'].items():retain(relative,row)
    capture=read(C/'evidence/native-explicit-e7-source-capture-v1/result.json','391831f31cbdda21a5767aaf1a0f238d6657d133aad7ddf585acd99ff3533a9f')
    capture_manifest=read(C/'evidence/native-explicit-e7-source-capture-v1/manifest.json','8d121f852529f04ee16d619dfba2407b9409918dfbb1f3d491548acca5d600ef')
    require(capture['file_count']==61 and capture['bytes']==1027281 and capture['all_source_bytes_and_identities_unchanged']is True,'exact authorized source capture')
    for name,row in capture_manifest['files'].items():bind(C/'evidence/native-explicit-e7-source-capture-v1'/name,row['sha256'],row['bytes'])
    for name,row in capture['files'].items():retain(installed[name]['relative_source'],row)
    capture3=read(C/'evidence/native-explicit-e7-source-capture-v3/result.json','0e240a80e70806d21197d3078ee962c02a239378379a41f0080c3e704aafe895')
    capture3_manifest=read(C/'evidence/native-explicit-e7-source-capture-v3/manifest.json','ded81e41974b2c05016714d0444c64a678dff2d6afc695bb3f01f0a5395336eb')
    require(capture3['file_count']==236 and capture3['bytes']==4131868 and capture3['all_source_bytes_and_identities_unchanged']is True,'exact authorized retry source capture')
    for name,row in capture3_manifest['files'].items():bind(C/'evidence/native-explicit-e7-source-capture-v3'/name,row['sha256'],row['bytes'])
    for name,row in capture3['files'].items():retain(installed[name]['relative_source'],row)
    capture4=read(C/'evidence/native-explicit-e7-source-capture-v4/result.json','8b5820faf8d280b488a97ece632ece04872a3bed23e66799409f4db717cd5904')
    capture4_manifest=read(C/'evidence/native-explicit-e7-source-capture-v4/manifest.json','5406f2dc5253705c0df9c4bd40a3200937f83a786d6900783a6d5a3172ad2fb3')
    require(capture4['file_count']==486 and capture4['bytes']==5765809 and capture4['all_source_bytes_and_identities_unchanged']is True,'exact authorized third source wave')
    for name,row in capture4_manifest['files'].items():bind(C/'evidence/native-explicit-e7-source-capture-v4'/name,row['sha256'],row['bytes'])
    for name,row in capture4['files'].items():retain(installed[name]['relative_source'],row)
    e7_source=bind(C/'native_explicit_e7_private_requirements_v1.py','700a1da709db7dc4ad4ae28e1a2c3dbbde16fc9f4956f7928df91bca251281d3',retain=True)
    capture5=read(C/'evidence/native-explicit-e7-source-capture-v5/result.json','a3b58c1431020fd09524932df5e6953536fca2aef83a83476073df534b58113c')
    capture5_manifest=read(C/'evidence/native-explicit-e7-source-capture-v5/manifest.json','78520c0b4305f7e3265bda46cdb5a1c0031d33b436497fea8825519b3a379fdf')
    require(capture5['file_count']==618 and capture5['bytes']==7382441 and capture5['all_source_bytes_and_identities_unchanged']is True,'exact authorized fourth source wave')
    for name,row in capture5_manifest['files'].items():bind(C/'evidence/native-explicit-e7-source-capture-v5'/name,row['sha256'],row['bytes'])
    for name,row in capture5['files'].items():retain(installed[name]['relative_source'],row)
    capture6=read(C/'evidence/native-explicit-e7-source-capture-v6/result.json','634b02593155f868115200d63c743198873a7373d05a32761d85d903d0feb52e')
    capture6_manifest=read(C/'evidence/native-explicit-e7-source-capture-v6/manifest.json','a9eec9ecfc4f4fd5bb319da664ae2179e385fc56c512a4cf76f74d6c59e56a18')
    require(capture6['file_count']==367 and capture6['bytes']==2676683 and capture6['all_source_bytes_and_identities_unchanged']is True,'exact authorized fifth source wave')
    for name,row in capture6_manifest['files'].items():bind(C/'evidence/native-explicit-e7-source-capture-v6'/name,row['sha256'],row['bytes'])
    for name,row in capture6['files'].items():retain(installed[name]['relative_source'],row)
    capture7=read(C/'evidence/native-explicit-e7-source-capture-v7/result.json','e6c50dbdef6e8d77e9090c61e9a42ebb60b9333aa214aca158374dfd929107fe')
    capture7_manifest=read(C/'evidence/native-explicit-e7-source-capture-v7/manifest.json','2061b6ef6b44e9f6000476b66c790dcc44c7e8ae42a70c333f886bbaafc1b50e')
    require(capture7['file_count']==276 and capture7['bytes']==1870556 and capture7['all_source_bytes_and_identities_unchanged']is True,'exact authorized sixth source wave')
    for name,row in capture7_manifest['files'].items():bind(C/'evidence/native-explicit-e7-source-capture-v7'/name,row['sha256'],row['bytes'])
    for name,row in capture7['files'].items():retain(installed[name]['relative_source'],row)
    capture8=read(C/'evidence/native-explicit-e7-source-capture-v8/result.json','e9305e34d5cebfe0263057723e511ba0da17a2bb5930d2042d255662f6906fbc')
    capture8_manifest=read(C/'evidence/native-explicit-e7-source-capture-v8/manifest.json','f61e1f10186acc79f60244efa38f99af8f80888909ba9249b3e75190f763f3ee')
    require(capture8['file_count']==196 and capture8['bytes']==3337948 and capture8['all_source_bytes_and_identities_unchanged']is True,'exact authorized seventh source wave')
    for name,row in capture8_manifest['files'].items():bind(C/'evidence/native-explicit-e7-source-capture-v8'/name,row['sha256'],row['bytes'])
    for name,row in capture8['files'].items():retain(installed[name]['relative_source'],row)
    capture9=read(C/'evidence/native-explicit-e7-source-capture-v9/result.json','da78b4386a09704695d03889b1294f5af87a915c2d99652b7c6870f440363bc3')
    capture9_manifest=read(C/'evidence/native-explicit-e7-source-capture-v9/manifest.json','44207e5beeefbef57048ed42796569f1b560f69bf52dff742c4fb4c9738ac460')
    require(capture9['file_count']==49 and capture9['bytes']==942540 and capture9['all_source_bytes_and_identities_unchanged']is True,'exact authorized eighth source wave')
    for name,row in capture9_manifest['files'].items():bind(C/'evidence/native-explicit-e7-source-capture-v9'/name,row['sha256'],row['bytes'])
    for name,row in capture9['files'].items():retain(installed[name]['relative_source'],row)
    capture10=read(C/'evidence/native-explicit-e7-source-capture-v10/result.json','5ad45d694013835bd42ab719e250801b9bd6949b1b3c8f9a56afa6ff1f567e5a')
    capture10_manifest=read(C/'evidence/native-explicit-e7-source-capture-v10/manifest.json','3394965f0e862eb583cb09a9d3187a6a0bb608a97a27e960dba1f7f3a9f80603')
    require(capture10['file_count']==27 and capture10['bytes']==156309 and capture10['all_source_bytes_and_identities_unchanged']is True,'exact authorized ninth source wave')
    for name,row in capture10_manifest['files'].items():bind(C/'evidence/native-explicit-e7-source-capture-v10'/name,row['sha256'],row['bytes'])
    for name,row in capture10['files'].items():retain(installed[name]['relative_source'],row)
    capture11=read(C/'evidence/native-explicit-e7-source-capture-v11/result.json','0bf697a8f86e21eac53c3f25c7d579e11711764cd052f89962c3371dd0a10b3d')
    capture11_manifest=read(C/'evidence/native-explicit-e7-source-capture-v11/manifest.json','a3a21c7af42213f9a98b3417538a654dac44206678b54dc14a789cfe6dcad590')
    require(capture11['file_count']==13 and capture11['bytes']==91392 and capture11['all_source_bytes_and_identities_unchanged']is True,'exact authorized tenth source wave')
    for name,row in capture11_manifest['files'].items():bind(C/'evidence/native-explicit-e7-source-capture-v11'/name,row['sha256'],row['bytes'])
    for name,row in capture11['files'].items():retain(installed[name]['relative_source'],row)
    capture12=read(C/'evidence/native-explicit-e7-source-capture-v12/result.json','016a8b2a86cc73eb172a44a285720d940ea685ef00011fc0bec04f281715d006')
    capture12_manifest=read(C/'evidence/native-explicit-e7-source-capture-v12/manifest.json','92001b21ce0774b148682640aa1983ce1fd880d79aac78fc77dcaf32c85f330c')
    require(capture12['file_count']==14 and capture12['bytes']==49327 and capture12['all_source_bytes_and_identities_unchanged']is True,'exact authorized eleventh source wave')
    for name,row in capture12_manifest['files'].items():bind(C/'evidence/native-explicit-e7-source-capture-v12'/name,row['sha256'],row['bytes'])
    for name,row in capture12['files'].items():retain(installed[name]['relative_source'],row)
    capture13=read(C/'evidence/native-explicit-e7-source-capture-v13/result.json','70e8e1488c022fa2fd4b72f4a204bb1d90931d9433d28a5b79c2011ab3bebdb8')
    capture13_manifest=read(C/'evidence/native-explicit-e7-source-capture-v13/manifest.json','90fd773cf57b03b2ce34ae9f1bee54ceaee76e436767f8a03cb9035ac062d329')
    require(capture13['file_count']==8 and capture13['bytes']==43196 and capture13['all_source_bytes_and_identities_unchanged']is True,'exact authorized twelfth source wave')
    for name,row in capture13_manifest['files'].items():bind(C/'evidence/native-explicit-e7-source-capture-v13'/name,row['sha256'],row['bytes'])
    for name,row in capture13['files'].items():retain(installed[name]['relative_source'],row)
    capture14=read(C/'evidence/native-explicit-e7-source-capture-v14/result.json','74613f671fe1ec7300f79b3724929ff4cbe46830369bf91bdc486dacf27eebd1')
    capture14_manifest=read(C/'evidence/native-explicit-e7-source-capture-v14/manifest.json','62dd1a0a43a6ae2990ccb74d83f3666a67967636992a7bfb5b32b837c8139b09')
    require(capture14['file_count']==5 and capture14['bytes']==26433 and capture14['all_source_bytes_and_identities_unchanged']is True,'exact authorized thirteenth source wave')
    for name,row in capture14_manifest['files'].items():bind(C/'evidence/native-explicit-e7-source-capture-v14'/name,row['sha256'],row['bytes'])
    for name,row in capture14['files'].items():retain(installed[name]['relative_source'],row)
    capture15=read(C/'evidence/native-explicit-e7-source-capture-v15/result.json','7b1124842828118b4d0d8351ab10f3eaa623d835421bf25f0e9ff20af420e432')
    capture15_manifest=read(C/'evidence/native-explicit-e7-source-capture-v15/manifest.json','a5f14e64759b53ffe65efe291d2ba6db3dc7d3c60f152fa186d47af7a6486a41')
    require(capture15['file_count']==15 and capture15['bytes']==73419 and capture15['all_source_bytes_and_identities_unchanged']is True,'exact authorized fourteenth source wave')
    for name,row in capture15_manifest['files'].items():bind(C/'evidence/native-explicit-e7-source-capture-v15'/name,row['sha256'],row['bytes'])
    for name,row in capture15['files'].items():retain(installed[name]['relative_source'],row)
    capture16=read(C/'evidence/native-explicit-e7-source-capture-v16/result.json','8f4108f2c28f674af8d5ccf54a1b571e40e22ceeeeec0dbf65e8197fc2c314d5')
    capture16_manifest=read(C/'evidence/native-explicit-e7-source-capture-v16/manifest.json','c495699fb5c757c3182fc2d5a5d03eef0dae7ae1f920541f09d882a095e668f9')
    require(capture16['file_count']==8 and capture16['bytes']==51695 and capture16['all_source_bytes_and_identities_unchanged']is True,'exact authorized fifteenth source wave')
    for name,row in capture16_manifest['files'].items():bind(C/'evidence/native-explicit-e7-source-capture-v16'/name,row['sha256'],row['bytes'])
    for name,row in capture16['files'].items():retain(installed[name]['relative_source'],row)
    capture17=read(C/'evidence/native-explicit-e7-source-capture-v17/result.json','dd6370a015e882eba5f279a7b2de03f5d9b598659dbe857943eb9b3206319da9')
    capture17_manifest=read(C/'evidence/native-explicit-e7-source-capture-v17/manifest.json','7634657484125d8c5035148b6cf6080e1dc389e581757d69e280187bf53d0065')
    require(capture17['file_count']==3 and capture17['bytes']==4519 and capture17['all_source_bytes_and_identities_unchanged']is True,'exact authorized sixteenth source wave')
    for name,row in capture17_manifest['files'].items():bind(C/'evidence/native-explicit-e7-source-capture-v17'/name,row['sha256'],row['bytes'])
    for name,row in capture17['files'].items():retain(installed[name]['relative_source'],row)
    capture18=read(C/'evidence/native-explicit-e7-source-capture-v18/result.json','e8d15c3be4f86a47dfc208b1119adcea320ed6251d7213461258a407ecc4f313')
    capture18_manifest=read(C/'evidence/native-explicit-e7-source-capture-v18/manifest.json','5068d06e3c7e7f519848785016ed11875a8e43e070fad5e7485bce2dff73d84b')
    require(capture18['file_count']==2 and capture18['bytes']==3677 and capture18['all_source_bytes_and_identities_unchanged']is True,'exact authorized seventeenth source wave')
    for name,row in capture18_manifest['files'].items():bind(C/'evidence/native-explicit-e7-source-capture-v18'/name,row['sha256'],row['bytes'])
    for name,row in capture18['files'].items():retain(installed[name]['relative_source'],row)
    require(len(original_roots)==1,'exact recorded distribution source root');original_root=next(iter(original_roots))
    # Separate semantic-route controls are not silently added to the root imports.
    route_controls=['Lean.Language.Lean','Lean.Elab.ParseImportsFast']
    with pure():
        cat=load('native_helper_artifact_contract_v2',controls['native_helper_artifact_contract_v2.py'])
        core=load('native_helper_semantics_core_v2',controls['native_helper_semantics_core_v2.py'])
        e7=load('native_explicit_e7_private_requirements_v1',e7_source)
        catalog=cat.Catalog('4.37.0-nightly-2026-10-20',packages,[])
        local={'.'.join(k[1]):(k,m)for k,m in catalog.modules.items()}
        require(not(set(local)&set(installed)),'local/distribution source name collision')
        root=core.parse_header(audit_raw);require(not root.is_module and not root.prelude,'exact non-module root')
        require([i['name']for i in imported(root)[2:]]==ROOT_IMPORTS==spec['alias_candidate']['direct_imports'],'exact eleven explicit imports')
        nodes={};missing={};parser_errors={};pending=[('NativeExplicitAuditV1',False)];processed={};edges=[];reasons=collections.defaultdict(list)
        root_row={'source_class':'external_alias_root','raw':audit_raw,'source_sha256':hashlib.sha256(audit_raw).hexdigest(),'snapshot':str(AUDIT/'NativeExplicitAuditV1.lean')}
        def resolve(name):
            if name=='NativeExplicitAuditV1':return root_row
            if name in local:
                k,m=local[name];raw=packages[k[0]]['sources'][m.source];ident='module:'+k[0]+':'+name+':ir';b=bindings['workspaces']['conagua'].get(ident)
                return {'source_class':'project_source','raw':raw,'source_sha256':m.digest,'package':k[0],'source_relative':m.source,'E3_E6_IR_producer':ident if b else None,'E3_E6_source_context':None if b is None else b['effective_context']}
            require(name in installed,'no source inventory entry for '+name)
            if name not in source_records:return None
            r=source_records[name];return {'source_class':'distribution_source','raw':r['raw'],'source_sha256':r['sha256'],'snapshot':r['snapshot'],'source_relative':r['relative_source']}
        while pending:
            name,meta=pending.pop(0)
            if name in processed and (processed[name]or not meta):continue
            processed[name]=meta or processed.get(name,False)
            row=resolve(name)
            if row is None:missing[name]=installed[name];continue
            try:
                header=core.parse_header(row['raw'])
                e7.validate_source_header(header.is_module,imported(header))
            except ValueError as error:parser_errors[name]=str(error);continue
            if name not in nodes:
                nodes[name]={k:v for k,v in row.items()if k!='raw'}|{'module_header':header.is_module,'prelude':header.prelude,'ordered_imports':imported(header),'full_private_source_requirement':name!='NativeExplicitAuditV1','hasData':name!='NativeExplicitAuditV1','importAll':name!='NativeExplicitAuditV1','irPhases':'all'if name!='NativeExplicitAuditV1'else None,'needsIR':name!='NativeExplicitAuditV1','needsIRTrans':meta}
                for index,imp in enumerate(imported(header)):
                    edge={'from':name,'index':index,**imp};edges.append(edge);reasons[imp['name']].append(edge)
            nodes[name]['needsIRTrans']=processed[name]
            for imp in imported(header):pending.append((imp['name'],meta or imp['meta']))
        require(not DENIED,'no external operations')
    proposal=[]
    for name in sorted(set(missing)|{n for n in route_controls if n not in source_records}):
        row=installed[name];selected_inventory[row['inventory_key']]=inventory[row['inventory_key']]
        proposal.append({'module':name,**row,'original_absolute_path':original_root+row['relative_source'],'destination_relative':'sources/nightly/'+row['relative_source'],'reason':'concrete_import_frontier'if name in missing else'separate_semantic_route_control','known_incoming_edges':reasons[name],'current_source_observed':False})
    companions=[]
    for name,row in sorted(nodes.items()):
        if name=='NativeExplicitAuditV1':continue
        paths=['olean','olean.server','olean.private','ir.sig','ir']if row['module_header']else['olean']
        companions.append({'module':name,'source_sha256':row['source_sha256'],'module_header_from_retained_source':row['module_header'],'required_ordered_olean_parts':paths[:3]if row['module_header']else['olean'],'required_ordered_ir_parts':['ir.sig','ir']if row['module_header']else None,'source_private_requirement_model':e7.companion_requirements(row['module_header']),'actual_provider_root':None,'actual_companion_bytes_or_hashes':None,'compiled_ModuleData_isModule_and_imports_must_match_source':True,'legacy_ir_sig_lookup_and_absence_must_be_observed':not row['module_header'],'E3_E6_IR_producer':row.get('E3_E6_IR_producer')})
    save('source-frontier.json',{'schema':'native_explicit_e7_source_frontier_v1','alias_sha256':hashlib.sha256(audit_raw).hexdigest(),'explicit_ordered_imports':ROOT_IMPORTS,'effective_root_imports':imported(root),'nodes':nodes,'edges':edges,'missing_source_names':sorted(missing),'parser_blockers':parser_errors,'source_header_closure_complete':not missing and not parser_errors,'compiled_metadata_or_provider_closure_complete':False,'companions':companions,'missing_source_companion_requirements':{n:e7.companion_requirements(None)for n in sorted(missing)},'actual_runtime_acceptance':False,'proof_acceptance':False,'full_port_complete':False})
    save('source-acquisition-proposal.json',{'schema':'native_explicit_e7_finite_source_acquisition_proposal_v1','authorized':False,'executed':False,'inventory':{'path':str(INVENTORY),'sha256':INV_SHA,'compressed_bytes':901086,'decompressed_cap':64*1024**2,'single_member_EOF_and_no_trailing_data_checked':True},'recorded_source_root':original_root,'files':proposal,'file_count':len(proposal),'bytes':sum(r['bytes']for r in proposal),'selection':'Only exact current frontier leaves plus two named semantic route controls. No recursive acquisition or future import expansion is authorized.','source_only':True,'new_snapshot_destination_must_be_fresh':True,'no_compiled_or_provider_leaves':True,'root_bounded_clearance_required':True,'full_port_complete':False})
    save('selected-inventory-rows.json',selected_inventory)
    for path,row in list(PINS.items()):bind(path,row['sha256'],row['bytes'],old=row)
    save('input-pins.json',PINS)
    summary={'known_nodes':len(nodes),'project_nodes':sum(r['source_class']=='project_source'for r in nodes.values()),'distribution_nodes':sum(r['source_class']=='distribution_source'for r in nodes.values()),'known_edges':len(edges),'missing_sources':len(missing),'parser_blockers':parser_errors,'proposal_files':len(proposal),'proposal_bytes':sum(r['bytes']for r in proposal),'retained_distribution_sources':len(source_records),'inventory_Lean_source_entries':len(installed),'checked_inputs':len(PINS),'full_port_complete':False}
    save('summary.json',summary);print(json.dumps(summary,sort_keys=True),flush=True)

run()
