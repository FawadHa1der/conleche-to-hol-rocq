"""Independent bounded AST-only tests of the preserved binding draft.
No origin payload, executable, object, archive, process or resource is read.
The failing cases are preserved evidence of invalid fictional data accepted by
this draft; they are not production acceptance fixtures.
"""
import ast
import hashlib
import json
import math
from pathlib import Path, PurePosixPath
import re
import struct
import unittest

HERE=Path(__file__).resolve().parent
CLOUD=HERE.parents[2]
SOURCE=HERE/'binding-source-independent-draft-v1.py'

def extract(path, names, namespace):
    tree=ast.parse(path.read_text())
    body=[n for n in tree.body if isinstance(n,ast.FunctionDef) and n.name in names]
    exec(compile(ast.Module(body=body,type_ignores=[]),'<AST-selected-pure-functions>','exec'),namespace)

E={'math':math,'Path':PurePosixPath,'require':lambda ok,msg:None if ok else (_ for _ in ()).throw(ValueError(msg))}
extract(CLOUD/'hol_remaining100_snapshot_v2.py',{'same_json'},E)
extract(CLOUD/'hol_remaining100_evidence_v3.py',{'natural','finite_seconds','memory_headroom','process_identity','check_policy'},E)
N={'hashlib':hashlib,'json':json,'math':math,'re':re,'struct':struct,'PurePosixPath':PurePosixPath,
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
      'policy':policy,'status':'not_started','exit_code':None,'failure':None,'executable':executable,'inputs':{},'expected_outputs':[]}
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
        b,m,e,r=job();self.assertEqual(N['pure_job_receipt'](b,m,e,{}),r)

    def test_final_command_deadline_violation_refused(self):
        b,m,e,r=job();r['elapsed_seconds']=31;b[m['receipt']]=encoded(r)
        with self.assertRaises(ValueError):N['pure_job_receipt'](b,m,e,{})

    def test_final_reserve_violation_refused(self):
        b,m,e,r=job();b[m['final_memory']]=encoded(memory(GIB));r['evidence_files']['final-memory.json']=N['sha'](b[m['final_memory']]);b[m['receipt']]=encoded(r)
        with self.assertRaises(ValueError):N['pure_job_receipt'](b,m,e,{})

    def test_executable_outside_authenticated_inputs_refused(self):
        b,m,e,r=job()
        with self.assertRaises(ValueError):N['pure_job_receipt'](b,m,e,{})

    def test_soname_without_actual_loader_selection_refused(self):
        b={'artifacts/runtime':fictional_elf(needed='libfake.so',rpath='/selected'),
           'artifacts/library':fictional_elf(soname='libfake.so')}
        artifacts={name:{'kind':'elf','path':path}for name,path in (('artifacts/runtime','/fictional/runtime'),('artifacts/library','/unselected/libfake.so'))}
        resolutions={'artifacts/runtime':{'needed':{'libfake.so':'artifacts/library'},'interpreter':None},'artifacts/library':{'needed':{},'interpreter':None}}
        with self.assertRaises(ValueError):N['native_relation'](b,artifacts,resolutions,{}, {'units':[],'primitive_exports':{}})

    def test_orphan_object_metadata_refused(self):
        baseline=['Dynlink',N['BOOTSTRAP']];load=['FictionalProof'];units=[];artifacts={}
        for name in baseline+load:
            origin='toolchain'if name=='Dynlink'else'fresh36';cmi='artifacts/'+name+'.cmi';code='artifacts/'+name+'.cmo'
            artifacts[cmi]={'kind':'cmi','origin':origin};artifacts[code]={'kind':'cmo','origin':origin}
            units.append({'unit':name,'cmi_member':cmi,'code_member':code,'self_crc':'a'*32,'interface_imports':{name:'a'*32},
              'required_initializers':[],'global_reads':[],'provided_globals':[name],'primitives':[],'origin':origin})
        artifacts['artifacts/uninspected.cmo']={'kind':'cmo','origin':'toolchain'}
        metadata={'schema':'hol_stage2_complete_ocaml_provider_metadata_v1','units':units,'baseline_registry':sorted(baseline),
          'baseline_initializer_order':baseline,'primitive_exports':{},'metadata_source_review_sha256':'b'*64}
        with self.assertRaises(ValueError):N['provider_relation'](metadata,artifacts,baseline,load,[])

if __name__=='__main__':unittest.main()
