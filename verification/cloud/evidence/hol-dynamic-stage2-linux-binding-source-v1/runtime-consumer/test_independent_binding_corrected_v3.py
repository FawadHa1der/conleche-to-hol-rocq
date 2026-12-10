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
import struct
import unittest

HERE=Path(__file__).resolve().parent
CLOUD=HERE.parents[2]
SOURCE=HERE/'binding-source-independent-corrected-v2.py'

def extract(path, names, namespace):
    tree=ast.parse(path.read_text())
    body=[n for n in tree.body if isinstance(n,ast.FunctionDef) and n.name in names]
    exec(compile(ast.Module(body=body,type_ignores=[]),'<AST-selected-pure-functions>','exec'),namespace)

E={'math':math,'Path':PurePosixPath,'require':lambda ok,msg:None if ok else (_ for _ in ()).throw(ValueError(msg))}
extract(CLOUD/'hol_remaining100_snapshot_v2.py',{'same_json'},E)
extract(CLOUD/'hol_remaining100_evidence_v3.py',{'natural','finite_seconds','memory_headroom','process_identity','check_policy'},E)
N={'datetime':datetime.datetime,'hashlib':hashlib,'json':json,'math':math,'re':re,'struct':struct,'PurePosixPath':PurePosixPath,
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

if __name__=='__main__':unittest.main()
