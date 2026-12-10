"""Independent bounded AST-only tests of the preserved binding draft.
No origin payload, executable, object, archive, process or resource is read.
The failing cases are preserved evidence of invalid fictional data accepted by
this draft; they are not production acceptance fixtures.
"""
import ast
import copy
import datetime
import hashlib
import json
import math
from pathlib import Path, PurePosixPath
import re
import shlex
import struct
import unittest

HERE=Path(__file__).resolve().parent
CLOUD=HERE.parents[2]
SOURCE=HERE/'binding-source-independent-path-corrected-v5.py'

def extract(path, names, namespace):
    tree=ast.parse(path.read_text())
    body=[n for n in tree.body if isinstance(n,ast.FunctionDef) and n.name in names]
    exec(compile(ast.Module(body=body,type_ignores=[]),'<AST-selected-pure-functions>','exec'),namespace)

E={'math':math,'Path':PurePosixPath,'require':lambda ok,msg:None if ok else (_ for _ in ()).throw(ValueError(msg))}
extract(CLOUD/'hol_remaining100_snapshot_v2.py',{'same_json'},E)
extract(CLOUD/'hol_remaining100_evidence_v3.py',{'natural','finite_seconds','memory_headroom','process_identity','check_policy'},E)
N={'datetime':datetime.datetime,'hashlib':hashlib,'json':json,'math':math,'re':re,'shlex':shlex,'struct':struct,'PurePosixPath':PurePosixPath,
   **{k:E[k]for k in ('memory_headroom','process_identity','check_policy')}}
tree=ast.parse(SOURCE.read_text())
body=[]
for node in tree.body:
    if isinstance(node,ast.FunctionDef):body.append(node)
    elif isinstance(node,ast.Assign):
        try:ast.literal_eval(node.value)
        except (ValueError,TypeError):continue
        body.append(node)
exec(compile(ast.Module(body=body,type_ignores=[]),'<preserved-binding-pure-definitions>','exec'),N)

GIB=2**30
AUTH_INPUTS={'/fictional/tool':'a'*64}

def encoded(v):return (json.dumps(v,sort_keys=True,separators=(',',':'))+'\n').encode()
def memory(available=16*GIB):
    return {'host_total_bytes':32*GIB,'host_available_bytes':available,
      'scope':'visible cgroup v2 ancestors; host ancestors outside namespace are unobservable',
      'cgroups':[{'path':'/fictional','usage_bytes':0,'limits_bytes':{'memory.max':32*GIB,'memory.high':None},'events':{'oom':0,'oom_kill':0}}],
      'effective_headroom_bytes':available}

def job():
    executable={'path':'/fictional/tool','sha256':'a'*64}
    expected={'command':['/fictional/tool'],'cwd':'/fictional','seconds':30,'outputs':[],'executable':executable}
    policy={'timeout_seconds':30,'rss_cap_bytes':GIB,'reserve_bytes':7*GIB,'sampling_seconds':0.1,
      'admission':'headroom >= RSS cap + reserve','live':'headroom >= reserve; summed process-group RSS <= cap',
      'warning':'sampling is not an allocation reservation or hard cgroup limit'}
    request={'schema':1,'started_utc':'2026-01-01T00:00:00+00:00','command':expected['command'],'cwd':'/fictional',
      'runner_sha256':N['RUNNER_SHA'],'full_port_complete':False,'proof_acceptance':False,'scope':'command execution evidence only',
      'policy':policy,'status':'not_started','exit_code':None,'failure':None,'executable':executable,'inputs':dict(AUTH_INPUTS),'expected_outputs':[]}
    leader={'pid':200,'pgrp':200,'ppid':100,'start_ticks':1000,'state':'S','rss_bytes':4096}
    members={k:'artifacts/'+k for k in ('receipt','request','admission','samples','final_memory','log')}
    bundle={members['request']:encoded(request),members['admission']:encoded(memory()),members['final_memory']:encoded(memory()),
      members['samples']:encoded({'memory':memory(),'members':[leader],'elapsed_seconds':0.1}),members['log']:b'fictional\n'}
    labels={'request.json':'request','admission.json':'admission','samples.jsonl':'samples','final-memory.json':'final_memory','command.log':'log'}
    receipt={**request,'status':'command_passed_not_proof_accepted','exit_code':0,'outputs':{},'leader':leader,
      'elapsed_seconds':0.2,'minimum_headroom_bytes':16*GIB,'sampled_peak_group_rss_bytes':4096,'children_peak_rss_kib':4,
      'children_peak_scope':'Linux cumulative child rusage for this runner process','finished_utc':'2026-01-01T00:00:00.200000+00:00',
      'evidence_files':{name:N['sha'](bundle[members[key]])for name,key in labels.items()}}
    bundle[members['receipt']]=encoded(receipt)
    return bundle,members,expected,receipt

def fictional_elf(needed=None,soname=None,rpath=None):
    raw=bytearray(512);raw[:7]=b'\x7fELF\x02\x01\x01'
    struct.pack_into('<HHI',raw,16,3,62,1);struct.pack_into('<Q',raw,32,64);struct.pack_into('<HHH',raw,52,64,56,2)
    struct.pack_into('<IIQQQQQQ',raw,64,1,5,0,0,0,512,512,4096)
    strings=bytearray(b'\0'); entries=[(5,320)]
    for tag,value in ((1,needed),(14,soname),(15,rpath)):
        if value is not None:entries.append((tag,len(strings)));strings.extend(value.encode()+b'\0')
    entries.extend(((10,len(strings)),(0,0)))
    struct.pack_into('<IIQQQQQQ',raw,120,2,4,176,176,176,len(entries)*16,len(entries)*16,8)
    for i,row in enumerate(entries):struct.pack_into('<qQ',raw,176+i*16,*row)
    raw[320:320+len(strings)]=strings
    return bytes(raw)

class IndependentBindingDraft(unittest.TestCase):
    def test_fictional_ordinary_job_reference(self):
        b,m,e,r=job();self.assertEqual(N['pure_job_receipt'](b,m,e,AUTH_INPUTS),r)

    def test_final_command_deadline_violation_refused(self):
        b,m,e,r=job();r['elapsed_seconds']=31;b[m['receipt']]=encoded(r)
        with self.assertRaises(ValueError):N['pure_job_receipt'](b,m,e,AUTH_INPUTS)

    def test_final_reserve_violation_refused(self):
        b,m,e,r=job();b[m['final_memory']]=encoded(memory(GIB));r['evidence_files']['final-memory.json']=N['sha'](b[m['final_memory']]);b[m['receipt']]=encoded(r)
        with self.assertRaises(ValueError):N['pure_job_receipt'](b,m,e,AUTH_INPUTS)

    def test_executable_outside_authenticated_inputs_refused(self):
        b,m,e,r=job()
        with self.assertRaises(ValueError):N['pure_job_receipt'](b,m,e,{})

    def test_soname_relation_is_only_candidate_with_mandatory_runtime_attestation(self):
        b={'artifacts/runtime':fictional_elf(needed='libfake.so',rpath='/selected'),
           'artifacts/library':fictional_elf(soname='libfake.so')}
        artifacts={name:{'kind':'elf','path':path}for name,path in (('artifacts/runtime','/fictional/runtime'),('artifacts/library','/unselected/libfake.so'))}
        resolutions={'artifacts/runtime':{'needed':{'libfake.so':'artifacts/library'},'interpreter':None},'artifacts/library':{'needed':{},'interpreter':None}}
        candidate=N['native_relation'](b,artifacts,resolutions,{}, {'units':[],'primitive_exports':{},'baseline_initializer_order':[]})
        self.assertEqual(candidate['artifacts/runtime']['rpath'],'/selected')
        # The public projection and its derived provider record explicitly require
        # runtime maps. The separate runtime suite rejects this selected-path mismatch.
        markers=[node for node in ast.walk(tree) if isinstance(node,ast.Dict) and any(isinstance(k,ast.Constant)and k.value=='requires_runtime_native_attestation' for k in node.keys)]
        self.assertTrue(markers)
        for node in markers:
            i=next(i for i,k in enumerate(node.keys)if isinstance(k,ast.Constant)and k.value=='requires_runtime_native_attestation')
            self.assertIs(node.values[i].value,True)

    def test_orphan_object_metadata_refused(self):
        baseline=['Dynlink',N['BOOTSTRAP']];load=['FictionalProof'];units=[];artifacts={}
        for name in baseline+load:
            origin='toolchain'if name=='Dynlink'else'fresh36';cmi='artifacts/'+name+'.cmi';code='artifacts/'+name+'.cmo'
            artifacts[cmi]={'kind':'cmi','origin':origin};artifacts[code]={'kind':'cmo','origin':origin}
            units.append({'unit':name,'cmi_member':cmi,'code_member':code,'self_crc':'a'*32,'interface_imports':{name:'a'*32},
              'required_initializers':[],'global_reads':[],'provided_globals':[name],'primitives':[],'origin':origin})
        artifacts['artifacts/uninspected.cmo']={'kind':'cmo','origin':'toolchain'}
        metadata={'schema':'hol_stage2_complete_ocaml_provider_metadata_v1','units':units,'baseline_registry':sorted(baseline),
          'baseline_initializer_order':baseline,'primitive_exports':{},'metadata_source_review_sha256':'b'*64,
          'code_containers':{row['code_member']:[row['unit']]for row in units},'linkage':{}}
        with self.assertRaises(ValueError):N['provider_relation'](metadata,artifacts,baseline,load,[])

class CorrectedClockAndTypes(unittest.TestCase):
    def test_summary_child_scope_and_utc_mutations_refuse(self):
        for field,value in (('sampled_peak_group_rss_bytes',4096.0),('minimum_headroom_bytes',float(16*GIB)),
                            ('children_peak_rss_kib',-1),('children_peak_scope','unrelated'),
                            ('started_utc','fictional'),('finished_utc','2025-01-01T00:00:00+00:00')):
            b,m,e,r=job();r[field]=value
            if field=='started_utc':
                request=N['strict_json'](b[m['request']]);request[field]=value;b[m['request']]=encoded(request);r['evidence_files']['request.json']=N['sha'](b[m['request']])
            b[m['receipt']]=encoded(r)
            with self.subTest(field=field):
                with self.assertRaises(ValueError):N['pure_job_receipt'](b,m,e,AUTH_INPUTS)

    def test_global_clock_binds_all_receipt_durations_and_last_finish(self):
        receipts=[encoded({'elapsed_seconds':1,'index':i})for i in range(39)]
        clock={'schema':'hol_stage2_complete_generation_clock_v1','clock':'CLOCK_MONOTONIC','generation_started_monotonic':1,
               'boot_id':'01234567-89ab-cdef-0123-456789abcdef','producer_identity':{'pid':1,'start_ticks':2,'executable_sha256':'a'*64},
               'source_review_sha256':'b'*64,'jobs':[{'receipt_sha256':N['sha'](raw),'started_monotonic':1+i*2,'finished_monotonic':2+i*2}for i,raw in enumerate(receipts)]}
        self.assertEqual(N['validate_generation_clock'](clock,receipts,'b'*64,'a'*64),(1,78))
        for mutation in ('missing','wrong_hash','short_duration','overlap','budget','wrong_boot','wrong_producer'):
            value=copy.deepcopy(clock)
            if mutation=='missing':value['jobs'].pop()
            elif mutation=='wrong_hash':value['jobs'][2]['receipt_sha256']='c'*64
            elif mutation=='short_duration':value['jobs'][2]['finished_monotonic']=value['jobs'][2]['started_monotonic']
            elif mutation=='overlap':value['jobs'][2]['started_monotonic']=1
            elif mutation=='budget':value['jobs'][-1]['finished_monotonic']=7202
            elif mutation=='wrong_boot':value['boot_id']='bad'
            else:value['producer_identity']['executable_sha256']='c'*64
            with self.subTest(mutation=mutation):
                with self.assertRaises(ValueError):N['validate_generation_clock'](value,receipts,'b'*64,'a'*64)

class FinalProjectionAndLinkage(unittest.TestCase):
    def test_runtime_projection_binds_real_byte_size_and_alias_identity(self):
        import sys
        sys.path.insert(0,str(CLOUD))
        import hol_stage2_linux_receipt_v1 as consumer
        def row(path,kind,ino,size=None,target=None):
            return {'canonical_path':path,'kind':kind,'dev':1,'ino':ino,'mode':{'directory':16877,'regular':33188,'symlink':41471}[kind],
                    'nlink':1,'size':size,'mtime_ns':2 if size is not None else None,'ctime_ns':3 if size is not None else None,'link_target':target}
        paths={'/':row('/','directory',10),'/fictional':row('/fictional','directory',11),
               '/fictional/input':row('/fictional/input','regular',12,1),
               '/fictional/link':row('/fictional/input','symlink',13,5,'input')}
        artifacts={'artifacts/input':{'path':'/fictional/link'}};bundle={'artifacts/input':b'x'};inputs={'/fictional/link':N['sha'](b'x')}
        projection=N['runtime_artifact_identities'](inputs,artifacts,{'paths':paths},bundle)
        consumer._input_paths(projection,inputs)
        origin={'inputs':inputs,'artifact_input_path_identities':projection,'origin_binding_path':'/late/o','provider_binding_path':'/late/p','request_digest_path':'/late/r'}
        observations={'initial':{'before':{'paths':copy.deepcopy(projection)}}}
        consumer._provider_identity_boundary(origin,observations)
        observations['initial']['before']['paths']['/fictional/input'][0][1]+=1
        with self.assertRaises(ValueError):consumer._provider_identity_boundary(origin,observations)
        paths['/fictional/input']['size']=2
        with self.assertRaises(ValueError):N['runtime_artifact_identities'](inputs,artifacts,{'paths':paths},bundle)

    def test_linker_selection_uses_admitted_search_order_and_exact_implicit_origin(self):
        artifacts={'u':{'kind':'cma','path':'/stdlib/unix.cma','origin':'toolchain'},
                   'shadow':{'kind':'cma','path':'/shadow/unix.cma','origin':'toolchain'},
                   'b':{'kind':'cmo','path':'/fictional/B.cmo','origin':'fresh36'},
                   'byte':{'kind':'bytecode','path':'/fictional/base.byte','origin':'fresh36'}}
        command=['/fictional/ocamlc','unix.cma','/fictional/B.cmo','-o','/fictional/base.byte']
        metadata={'code_containers':{'u':['Unix'],'shadow':['WrongUnix'],'b':[N['BOOTSTRAP']]},
                  'linkage':{'bytecode_member':'byte','explicit_arguments':command[1:-2],'implicit_standard_inputs':[],
                             'segments':[{'code_member':'u','units':['Unix']},{'code_member':'b','units':[N['BOOTSTRAP']]}]}}
        searches=['/shadow','/stdlib'];members={'/shadow':{},'/stdlib':{'unix.cma':{}}};order=['Unix',N['BOOTSTRAP']]
        N['bind_linkage'](metadata,artifacts,command,'/fictional/base.byte',order,searches,members,'/stdlib')
        members['/shadow']['unix.cma']={}
        with self.assertRaises(ValueError):N['bind_linkage'](metadata,artifacts,command,'/fictional/base.byte',order,searches,members,'/stdlib')
        members['/shadow']={};artifacts['fake_std']={'kind':'cma','path':'/elsewhere/stdlib.cma','origin':'toolchain'}
        metadata['linkage']['implicit_standard_inputs']=['fake_std']
        with self.assertRaises(ValueError):N['bind_linkage'](metadata,artifacts,command,'/fictional/base.byte',order,searches,members,'/stdlib')

class SourcePathAndPreprocessorDelta(unittest.TestCase):
    def fixture(self):
        parameters={'build':'/fictional/build','core':'/fictional/core','package_dirs':{'camlp5':'/fictional/toolchain/camlp5'}}
        artifacts={};trees={path:{}for path in ('/fictional/build','/fictional/core','/fictional/toolchain/camlp5')}
        for name in ('pa_lexer.cmo','pa_extend.cmo','q_MLast.cmo','pa_j.cmo'):
            directory=parameters['core']if name=='pa_j.cmo'else parameters['package_dirs']['camlp5']
            member='artifacts/'+name
            artifacts[member]={'path':directory+'/'+name,'kind':'cmo','origin':'accepted342'if name=='pa_j.cmo'else'toolchain',
                               'original_path':'/historical/core/pa_j.cmo'if name=='pa_j.cmo'else None}
            trees[directory][name]={'kind':'regular','canonical_path':directory+'/'+name}
        return parameters,artifacts,trees

    def test_exact_staged_source_argv_path(self):
        N['bind_staged_source_path']('/fictional/build/example.ml','/fictional/build','Example')
        for path in ('/elsewhere/example.ml','/fictional/build/other.ml','/fictional/build/nested/example.ml'):
            with self.subTest(path=path):
                with self.assertRaises(ValueError):N['bind_staged_source_path'](path,'/fictional/build','Example')

    def test_direct_preprocessor_unique_origin_and_membership(self):
        parameters,artifacts,trees=self.fixture()
        result=N['bind_preprocessor_inputs'](parameters,artifacts,trees,'/historical/core/pa_j.cmo')
        self.assertEqual(set(result),{'pa_lexer.cmo','pa_extend.cmo','q_MLast.cmo','pa_j.cmo'})
        for mutation in ('missing_tree','missing_file','shadow','unbound','wrong_kind','fresh_origin','wrong_core','toolchain_parser'):
            parameters,artifacts,trees=self.fixture()
            if mutation=='missing_tree':trees.pop('/fictional/core')
            elif mutation=='missing_file':trees['/fictional/toolchain/camlp5'].pop('pa_lexer.cmo')
            elif mutation=='shadow':trees['/fictional/build']['pa_lexer.cmo']={}
            elif mutation=='unbound':artifacts.pop('artifacts/pa_lexer.cmo')
            elif mutation=='wrong_kind':artifacts['artifacts/pa_lexer.cmo']['kind']='cma'
            elif mutation=='fresh_origin':artifacts['artifacts/pa_lexer.cmo']['origin']='fresh36'
            elif mutation=='wrong_core':
                trees['/fictional/core'].pop('pa_j.cmo');trees['/fictional/build']['pa_j.cmo']={};artifacts['artifacts/pa_j.cmo']['path']='/fictional/build/pa_j.cmo'
            else:artifacts['artifacts/pa_j.cmo']['origin']='toolchain'
            with self.subTest(mutation=mutation):
                with self.assertRaises(ValueError):N['bind_preprocessor_inputs'](parameters,artifacts,trees,'/historical/core/pa_j.cmo')

    def test_unrelated_accepted_object_cannot_be_renamed_as_parser(self):
        parameters,artifacts,trees=self.fixture()
        artifacts['artifacts/pa_j.cmo']['original_path']='/historical/build/unrelated.cmo'
        with self.assertRaises(ValueError):N['bind_preprocessor_inputs'](parameters,artifacts,trees,'/historical/core/pa_j.cmo')

class ExactHistoricalParserAndUnits(unittest.TestCase):
    def test_parser_origin_is_derived_from_pinned_command_and_input(self):
        result={'commands':[{'command':['/fictional/ocamlc','-pp','/fictional/camlp5r -I /historical/core pa_j.cmo','-c','a.ml']}],
                'inputs':{'/historical/core/pa_j.cmo':'a'*64}}
        self.assertEqual(N['accepted_parser_origin'](result),'/historical/core/pa_j.cmo')
        for mutation in ('missing_pp','wrong_tail','missing_core','missing_input','wrong_digest','two_origins','duplicate_pp'):
            bad=copy.deepcopy(result)
            if mutation=='missing_pp':bad['commands'][0]['command']=['/fictional/ocamlc']
            elif mutation=='wrong_tail':bad['commands'][0]['command'][2]+=' extra.cmo'
            elif mutation=='missing_core':bad['commands'][0]['command'][2]='pa_j.cmo'
            elif mutation=='missing_input':bad['inputs']={}
            elif mutation=='wrong_digest':bad['inputs']['/historical/core/pa_j.cmo']='bad'
            elif mutation=='two_origins':bad['commands'].append({'command':['/fictional/ocamlc','-pp','/fictional/camlp5r -I /different/core pa_j.cmo']})
            else:bad['commands'][0]['command']+=['-pp','/fictional/camlp5r -I /historical/core pa_j.cmo']
            with self.subTest(mutation=mutation):
                with self.assertRaises(ValueError):N['accepted_parser_origin'](bad)

    def test_preprocessor_actual_compilation_unit_names_are_exact(self):
        expected={'pa_lexer.cmo':'Pa_lexer','pa_extend.cmo':'Pa_extend','q_MLast.cmo':'Q_MLast','pa_j.cmo':'Pa_j'}
        selected={name:'artifacts/'+name for name in expected}
        metadata={'code_containers':{selected[name]:[unit]for name,unit in expected.items()}}
        N['bind_preprocessor_units'](selected,metadata)
        for name in expected:
            for values in ([],['Unrelated'],metadata['code_containers'][selected[name]]*2):
                bad=copy.deepcopy(metadata);bad['code_containers'][selected[name]]=values
                with self.subTest(name=name,values=values):
                    with self.assertRaises(ValueError):N['bind_preprocessor_units'](selected,bad)

if __name__=='__main__':unittest.main()
