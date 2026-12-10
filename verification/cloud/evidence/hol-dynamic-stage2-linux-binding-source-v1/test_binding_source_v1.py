"""Fictional pure-byte tests; never opens an actual proof/native/provider payload."""
import ast
import copy
import json
from pathlib import Path
import struct
import sys
import unittest

HERE=Path(__file__).resolve().parent
CLOUD=HERE.parents[1]
sys.path.insert(0,str(CLOUD))
import hol_stage2_linux_binding_v1 as B

def encoded(value):return B.canonical(value)+b'\n'
N=B.__dict__
GIB=2**30
fixture_tree=ast.parse((HERE/'runtime-consumer/test_independent_binding_draft_v1.py').read_text())
fixture_defs=[n for n in fixture_tree.body if isinstance(n,ast.FunctionDef)and n.name in ('memory','job','fictional_elf')]
exec(compile(ast.Module(body=fixture_defs,type_ignores=[]),'<preserved-fictional-fixture-definitions>','exec'),globals())
GIB=2**30

def valid_job():
    b,m,e,r=job();g={'/fictional/tool':'a'*64}
    q=json.loads(b[m['request']]);q['inputs']=g;r['inputs']=g
    b[m['request']]=encoded(q);r['evidence_files']['request.json']=B.sha(b[m['request']]);b[m['receipt']]=encoded(r)
    return b,m,e,r,g

def provider():
    baseline=['Dynlink',B.BOOTSTRAP];load=['FictionalProof'];units=[];artifacts={};containers={}
    for name in baseline+load:
        origin='toolchain'if name=='Dynlink'else'fresh36';cmi='artifacts/'+name+'.cmi';code='artifacts/'+name+'.cmo'
        artifacts[cmi]={'kind':'cmi','origin':origin};artifacts[code]={'kind':'cmo','origin':origin}
        units.append({'unit':name,'cmi_member':cmi,'code_member':code,'self_crc':'a'*32,'interface_imports':{name:'a'*32},
          'required_initializers':[],'global_reads':[],'provided_globals':[name],'primitives':[],'origin':origin})
        containers[code]=[name]
    return {'schema':'hol_stage2_complete_ocaml_provider_metadata_v1','units':units,'baseline_registry':sorted(baseline),
      'baseline_initializer_order':baseline,'primitive_exports':{},'metadata_source_review_sha256':'b'*64,
      'code_containers':containers,'linkage':{}},artifacts,baseline,load

def observation():
    def row(path,kind,ino,target=None):
        regular=kind!='directory'
        return {'canonical_path':'/real/file'if target else path,'kind':kind,'dev':1,'ino':ino,
          'mode':{'regular':0o100444,'directory':0o040755,'symlink':0o120777}[kind],'nlink':1,
          'size':4 if regular else None,'mtime_ns':1 if regular else None,'ctime_ns':1 if regular else None,'link_target':target}
    paths={'/':row('/','directory',1),'/real':row('/real','directory',2),'/real/file':row('/real/file','regular',3),
           '/alias':row('/alias','symlink',4,'real/file')}
    files={'/real/file':'a'*64,'/alias':'a'*64}
    state={'files':files,'paths':paths,'trees':{'/':{path[1:]:{'kind':v['kind'],'canonical_path':v['canonical_path']}for path,v in paths.items()if path!='/'}}}
    doc={'schema':'hol_stage2_complete_artifact_observations_v1','before':state,'after':copy.deepcopy(state),
      'observer_receipt_member':'observation-job/receipt.json','scope':'finite_before_after_content_identity_alias_membership'}
    artifacts={str(i):{'path':p,'sha256':pin}for i,(p,pin)in enumerate(files.items())}
    return doc,artifacts

def generation():
    receipts=[encoded({'elapsed_seconds':0.5,'fictional_job':i})for i in range(39)]
    value={'schema':'hol_stage2_complete_generation_clock_v1','clock':'CLOCK_MONOTONIC','generation_started_monotonic':10,
      'boot_id':'01234567-0123-0123-0123-0123456789ab','producer_identity':{'pid':200,'start_ticks':1000,'executable_sha256':'a'*64},
      'source_review_sha256':'b'*64,'jobs':[{'receipt_sha256':B.sha(raw),'started_monotonic':10+i,'finished_monotonic':11+i}for i,raw in enumerate(receipts)]}
    return value,receipts

class BindingSource(unittest.TestCase):
    def test_import_closure_is_pure(self):
        for filename in ('hol_stage2_linux_binding_v1.py','hol_stage2_linux_source_v1.py','hol_stage2_linux_audit_v1.py'):
            tree=ast.parse((CLOUD/filename).read_text())
            imports={node.module for node in tree.body if isinstance(node,ast.ImportFrom)}|{a.name for node in tree.body if isinstance(node,ast.Import)for a in node.names}
            self.assertFalse(imports&{'os','subprocess','resource','socket','linux_job','hol_stage2_linux_runtime_v1','hol_remaining100_evidence_v3'})
    def test_strict_json(self):
        for raw in (b'{"a":1,"a":2}',b'1e400',b'NaN',b'Infinity'):
            with self.subTest(raw=raw),self.assertRaises(ValueError):B.strict_json(raw)
        self.assertFalse(B.same_json({'a':False},{'a':0}))
    def test_inert_anchors(self):
        value=B.anchor_template();self.assertFalse(value['readiness']);self.assertFalse(value['full_port_complete'])
        self.assertTrue(all(v is None for v in value['expected_anchors'].values()))
    def test_staged_source_exact_compiler_path(self):
        B.bind_staged_source_path('/fictional/build/proof.ml','/fictional/build','Proof')
        with self.assertRaisesRegex(ValueError,'exact compiler cwd input'):
            B.bind_staged_source_path('/unbound/proof.ml','/fictional/build','Proof')
    def test_preprocessor_origin_and_shadow(self):
        params={'build':'/fictional/build','core':'/fictional/core','package_dirs':{'camlp5':'/fictional/camlp5'}}
        trees={path:{}for path in('/fictional/build','/fictional/core','/fictional/camlp5')};art={}
        for name in ('pa_lexer.cmo','pa_extend.cmo','q_MLast.cmo','pa_j.cmo'):
            parser=name=='pa_j.cmo';directory='/fictional/core'if parser else'/fictional/camlp5'
            trees[directory][name]={};art[name]={'path':directory+'/'+name,'kind':'cmo','origin':'accepted342'if parser else'toolchain','original_path':'/accepted/core/pa_j.cmo'if parser else None}
        self.assertEqual(set(B.bind_preprocessor_inputs(params,art,trees,'/accepted/core/pa_j.cmo')),set(art))
        art['pa_j.cmo']['original_path']='/accepted/build/unrelated.cmo'
        with self.assertRaisesRegex(ValueError,'exact accepted'):B.bind_preprocessor_inputs(params,art,trees,'/accepted/core/pa_j.cmo')
        art['pa_j.cmo']['original_path']='/accepted/core/pa_j.cmo'
        trees['/fictional/build']['pa_j.cmo']={}
        with self.assertRaisesRegex(ValueError,'shadowed preprocessor'):B.bind_preprocessor_inputs(params,art,trees,'/accepted/core/pa_j.cmo')
    def test_actual_parser_origin_and_compilation_unit(self):
        result={'commands':[{'command':['ocamlc','-pp','camlp5r -I /accepted/core pa_j.cmo']}],'inputs':{'/accepted/core/pa_j.cmo':'a'*64}}
        self.assertEqual(B.accepted_parser_origin(result),'/accepted/core/pa_j.cmo')
        result['commands'].append({'command':['ocamlc','-pp','camlp5r -I /different/core pa_j.cmo']})
        with self.assertRaisesRegex(ValueError,'ambiguous accepted'):B.accepted_parser_origin(result)
        names={'pa_lexer.cmo':'Pa_lexer','pa_extend.cmo':'Pa_extend','q_MLast.cmo':'Q_MLast','pa_j.cmo':'Pa_j'}
        selected={name:'artifacts/'+name for name in names};metadata={'code_containers':{selected[name]:[unit]for name,unit in names.items()}}
        B.bind_preprocessor_units(selected,metadata)
        metadata['code_containers']['artifacts/pa_j.cmo']=['Unrelated']
        with self.assertRaisesRegex(ValueError,'compilation unit'):B.bind_preprocessor_units(selected,metadata)
    def test_public_fictional_origin_refused(self):
        bundle={name:b'{}\n'for name in B.BASE_MEMBERS};pins={name:B.sha(raw)for name,raw in bundle.items()}
        anchors={'binding_spec_sha256':pins['binding-spec.json'],'actual_observations_sha256':pins['actual-observations.json'],
          'provider_metadata_sha256':pins['provider-metadata.json'],'complete_member_hashes':pins}
        with self.assertRaisesRegex(ValueError,'fake or substituted'):B.validate_binding_bundle(bundle,anchors)
    def test_ordinary_receipt_reference(self):
        b,m,e,r,g=valid_job();self.assertEqual(B.pure_job_receipt(b,m,e,g),r)
    def test_ordinary_receipt_numerics_and_time(self):
        mutations={'elapsed_seconds':31,'children_peak_rss_kib':False,'children_peak_scope':'wrong',
          'sampled_peak_group_rss_bytes':4096.0,'minimum_headroom_bytes':float(16*GIB),
          'started_utc':'not-time','finished_utc':'2025-01-01T00:00:00+00:00'}
        for key,value in mutations.items():
            b,m,e,r,g=valid_job();r[key]=value;b[m['receipt']]=encoded(r)
            if key=='started_utc':q=json.loads(b[m['request']]);q[key]=value;b[m['request']]=encoded(q)
            with self.subTest(key=key),self.assertRaises(ValueError):B.pure_job_receipt(b,m,e,g)
    def test_final_memory_floor(self):
        b,m,e,r,g=valid_job();b[m['final_memory']]=encoded(memory(GIB));r['evidence_files']['final-memory.json']=B.sha(b[m['final_memory']]);b[m['receipt']]=encoded(r)
        with self.assertRaisesRegex(ValueError,'reserve'):B.pure_job_receipt(b,m,e,g)
    def test_unauthenticated_executable(self):
        b,m,e,r,g=valid_job()
        with self.assertRaisesRegex(ValueError,'executable outside'):B.pure_job_receipt(b,m,e,{})
    def test_job_raw_mutation(self):
        b,m,e,r,g=valid_job();b[m['log']]+=b'changed'
        with self.assertRaisesRegex(ValueError,'command evidence'):B.pure_job_receipt(b,m,e,g)
    def test_provider_reference(self):
        md,art,base,loads=provider();self.assertEqual(set(B.provider_relation(md,art,base,loads,[])),set(base+loads))
    def test_provider_orphan_code(self):
        md,art,base,loads=provider();art['artifacts/unused.cmo']={'kind':'cmo','origin':'toolchain'}
        with self.assertRaisesRegex(ValueError,'orphan'):B.provider_relation(md,art,base,loads,[])
    def test_provider_orphan_interface(self):
        md,art,base,loads=provider();art['artifacts/unused.cmi']={'kind':'cmi','origin':'toolchain'}
        with self.assertRaisesRegex(ValueError,'uninspected interface'):B.provider_relation(md,art,base,loads,[])
    def test_provider_crc_and_initialization(self):
        for kind in ('crc','late','duplicate'):
            md,art,base,loads=provider()
            if kind=='crc':md['units'][0]['interface_imports']['Dynlink']='b'*32
            if kind=='late':md['units'][0]['required_initializers']=['FictionalProof']
            if kind=='duplicate':md['units'].append(copy.deepcopy(md['units'][0]))
            with self.subTest(kind=kind),self.assertRaises(ValueError):B.provider_relation(md,art,base,loads,[])
    def test_linkage_exact_explicit_and_implicit_order(self):
        art={'artifacts/unix':{'kind':'cma','origin':'toolchain','path':'/fictional/unix.cma'},
          'artifacts/proof':{'kind':'cmo','origin':'accepted342','path':'/fictional/proof.cmo'},
          'artifacts/std':{'kind':'cma','origin':'toolchain','path':'/fictional/stdlib.cma'},
          'artifacts/out':{'kind':'bytecode','origin':'fresh36','path':'/fictional/out.byte'}}
        md={'code_containers':{'artifacts/unix':['Unix'],'artifacts/proof':['Proof'],'artifacts/std':['Stdlib','Unused']},
          'linkage':{'bytecode_member':'artifacts/out','explicit_arguments':['unix.cma','/fictional/proof.cmo'],
            'implicit_standard_inputs':['artifacts/std'],'segments':[{'code_member':'artifacts/std','units':['Stdlib']},
              {'code_member':'artifacts/unix','units':['Unix']},{'code_member':'artifacts/proof','units':['Proof']}]}}
        argv=['/fictional/ocamlc','unix.cma','/fictional/proof.cmo','-o','out.byte']
        search=['/fictional'];members={'/fictional':{'unix.cma':{},'proof.cmo':{},'stdlib.cma':{}}}
        B.bind_linkage(md,art,argv,'/fictional/out.byte',['Stdlib','Unix','Proof'],search,members,'/fictional')
        for kind in ('omit','order','unlinked','implicit'):
            changed=copy.deepcopy(md)
            if kind=='omit':changed['linkage']['segments'][2]['units']=[]
            if kind=='order':changed['linkage']['segments'][1:]=reversed(changed['linkage']['segments'][1:])
            if kind=='unlinked':changed['linkage']['segments'][0]['code_member']='artifacts/out'
            if kind=='implicit':changed['linkage']['implicit_standard_inputs']=['artifacts/proof']
            with self.subTest(kind=kind),self.assertRaises(ValueError):B.bind_linkage(changed,art,argv,'/fictional/out.byte',['Stdlib','Unix','Proof'],search,members,'/fictional')
        with self.assertRaisesRegex(ValueError,'linker library'):
            B.bind_linkage(md,art,argv,'/fictional/out.byte',['Stdlib','Unix','Proof'],['/shadow','/fictional'],{**members,'/shadow':{'unix.cma':{}}},'/fictional')
    def test_observation_reference(self):
        doc,art=observation();self.assertEqual(B.validate_observations(doc,art),doc['before'])
    def test_observation_claimed_alias(self):
        doc,art=observation()
        for frame in ('before','after'):doc[frame]['paths']['/alias']['link_target']='missing'
        with self.assertRaisesRegex(ValueError,'alias resolution'):B.validate_observations(doc,art)
    def test_observation_hidden_member(self):
        doc,art=observation()
        for frame in ('before','after'):del doc[frame]['trees']['/']['real']
        with self.assertRaisesRegex(ValueError,'observed descendant'):B.validate_observations(doc,art)
    def test_observation_hardlink_or_change(self):
        for kind in ('hardlink','change'):
            doc,art=observation()
            if kind=='hardlink':
                for frame in ('before','after'):doc[frame]['paths']['/real/file']['nlink']=2
            else:doc['after']['files']['/real/file']='b'*64
            with self.subTest(kind=kind),self.assertRaises(ValueError):B.validate_observations(doc,art)
    def test_runtime_identity_join_and_raw_size(self):
        doc,art=observation();raw=b'test';pin=B.sha(raw)
        for row in art.values():row['sha256']=pin
        inputs={row['path']:pin for row in art.values()}
        bundle={member:raw for member in art}
        result=B.runtime_artifact_identities(inputs,art,doc['before'],bundle)
        self.assertEqual(set(result),{'/','/real','/real/file','/alias'})
        self.assertEqual(result['/alias'][1],'/real/file')
        doc['before']['paths']['/real/file']['size']=5
        with self.assertRaisesRegex(ValueError,'size differs'):B.runtime_artifact_identities(inputs,art,doc['before'],bundle)
    def test_elf_dependency_bytes(self):
        raw=fictional_elf(needed='libfake.so',rpath='/fictional')
        self.assertEqual(B.elf_dependencies(raw)['needed'],['libfake.so'])
        for raw in (raw[:128],b'notELF',raw[:18]+b'\x03\0'+raw[20:]):
            with self.assertRaises(ValueError):B.elf_dependencies(raw)
    def test_native_graph_is_candidate_only(self):
        bundle={'artifacts/run':fictional_elf(needed='libfake.so',rpath='/selected'),'artifacts/lib':fictional_elf(soname='libfake.so')}
        artifacts={name:{'kind':'elf','path':path,'sha256':B.sha(bundle[name])}for name,path in (('artifacts/run','/fictional/run'),('artifacts/lib','/unselected/libfake.so'))}
        resolutions={'artifacts/run':{'needed':{'libfake.so':'artifacts/lib'},'interpreter':None},'artifacts/lib':{'needed':{},'interpreter':None}}
        native=B.native_relation(bundle,artifacts,resolutions,{}, {'units':[],'baseline_initializer_order':[],'primitive_exports':{}})
        self.assertEqual(native['artifacts/run']['rpath'],'/selected')
        source=(CLOUD/'hol_stage2_linux_binding_v1.py').read_text()
        self.assertIn("'requires_runtime_native_attestation':True",source)
        self.assertIn("'native_loader_selection_claimed_from_static_SONAMEs':False",source)
    def test_generation_reference(self):
        clock,receipts=generation();self.assertEqual(B.validate_generation_clock(clock,receipts,'b'*64,'a'*64),(10,49))
    def test_generation_mutations(self):
        for kind in ('duration','chronology','budget','pin','boot','producer','count'):
            clock,receipts=generation()
            if kind=='duration':clock['jobs'][0]['finished_monotonic']=10.1
            if kind=='chronology':clock['jobs'][1]['started_monotonic']=10
            if kind=='budget':clock['jobs'][-1]['finished_monotonic']=8000
            if kind=='pin':clock['jobs'][0]['receipt_sha256']='c'*64
            if kind=='boot':clock['boot_id']='not-a-boot'
            if kind=='producer':clock['producer_identity']['executable_sha256']='c'*64
            if kind=='count':clock['jobs'].pop()
            with self.subTest(kind=kind),self.assertRaises(ValueError):B.validate_generation_clock(clock,receipts,'b'*64,'a'*64)
    def test_late_controls_do_not_embed_request_digest(self):
        templates={unit:(HERE/'controls-v4'/(unit.lower()+'.ml.in')).read_bytes()for unit in B.CONTROL_PINS}
        contract=json.loads((CLOUD/'evidence/hol-dynamic-stage2-linux-source-design-v1/exact-audit-contract.json').read_bytes())
        units=contract['exact_load_order'];paths=['/fictional/build/'+u.lower()+'.cmo'for u in units]
        sources=B.render_late_controls(templates,'/fictional/run','a'*64,paths,units)
        for raw in sources.values():
            self.assertNotIn(b'@@CONFIG@@',raw);self.assertIn(b'request-digest.txt',raw)
            self.assertNotIn(b'let request_digest = "',raw)

if __name__=='__main__':unittest.main()
