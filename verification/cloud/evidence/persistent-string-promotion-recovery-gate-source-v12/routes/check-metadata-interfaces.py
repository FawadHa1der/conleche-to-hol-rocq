"""Retained JSON interface fixture with deliberately fictional payload readers.

Only finite source/JSON descriptors are opened. A raw payload request records its
descriptor and returns fictional bytes, so this cannot establish input integrity,
physical capture, runtime admission, current absence, or proof acceptance.
"""
import ast,copy,hashlib,json,re
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';H=E/'persistent-string-promotion-recovery-gate-source-v12/routes'
checked={};requests=[];checks=[]
def check(name,value):
 if not value:raise ValueError(name)
 checks.append(name)
def read(p,h=None):
 p=Path(p);check('bounded source or JSON path '+p.name,p.is_relative_to(C)and p.suffix in('.json','.py')and not p.is_symlink())
 raw=p.read_bytes();sha=hashlib.sha256(raw).hexdigest();check('finite pinned bytes '+p.name,len(raw)<=16*1024**2 and(h is None or sha==h));checked[str(p)]=sha;return raw
def main():
 source=read(H/'recovery_operational_v12.draft.py');ns={'__name__':'_inert_metadata_fixture'};exec(compile(source,'<inert-metadata-fixture>','exec'),ns)
 stat=read(E/'launch-persistent-string-promotion-actual-v9.py','c56b5ef1ceab031936659f1c95c5d086150a3127f5d7303032e373a3fcfa9a6f')
 names={'require','integer','parse_proc_stat','validate_leader'};nodes=[n for n in ast.parse(stat).body if isinstance(n,ast.FunctionDef)and n.name in names]
 check('exact four pure identity helpers',len(nodes)==4);identity={'re':re};exec(compile(ast.Module(body=nodes,type_ignores=[]),'<pure-identities>','exec'),identity)
 recipe=json.loads(read(ns['V12_G6_ANCHORS']['recipe']['path'],ns['V12_G6_ANCHORS']['recipe']['sha256']))
 native_receipt=ns['V12_G6_ANCHORS']['receipt'];retained_receipt=E/'persistent-string-promotion-generation6-preservation-actual-v1/retained-attempt/receipt.json'
 class Memory:
  def doc(self,ref):
   p=retained_receipt if ref==native_receipt else Path(ref['path'])
   return json.loads(read(p,ref['sha256']))
  def raw(self,ref):
   requests.append(ref)
   if ref==ns['fixed']('post'):return read(ref['path'],ref['sha256'])
   if ref==ns['V12_G6_ANCHORS']['loader']:
    p=Path(ref['path']);raw=p.read_bytes();check('fixed inert loader source',len(raw)<4096 and hashlib.sha256(raw).hexdigest()==ref['sha256']);checked[str(p)]=ref['sha256'];return raw
   return b'FICTIONAL_PAYLOAD_READER_NOT_A_REAL_CAPTURE'
 mem=Memory()
 legacy={**identity,'RUNNER_SHA':'d6b55adeaba14a255d411e9fc37bad94a2850e5d0db41ea666de44f3a1c90de6',
 'v10_provenance':lambda *a:{'before_source':{'path':str(E/'pool-copy0-loop-conversion-repair-source-v1/before/AguaLArenaPoolCopy0Loop.v'),'sha256':'5bad3e10542268a6987daba1ef9b764848120fa87b06d6d1fc3dc94e49f29e3f'}},
 'v12_prior_pool_provenance':lambda *a:{'before_source':{'path':ns['V11_POOL_CHECKED_BEFORE'],'sha256':ns['V11_POOL_CHECKED_OLD']}},
 'v12_pool_provenance':lambda *a:{'before_source':{'path':ns['V12_POOL_CHECKED_BEFORE'],'sha256':ns['V12_POOL_CHECKED_OLD']},'manifest':ns['V12_G6_ANCHORS']['manifest'],'archive':ns['V12_G6_ANCHORS']['archive']}}
 history=mem.doc(ns['V12_PREFIX_HISTORY'])
 for sid in (42707,46293):
  spec=ns['V12_DIRECT_SPECS'][sid];receipt=mem.doc(spec['receipt'])
  check('observed floating timeout type '+str(sid),type(receipt['policy']['timeout_seconds'])is float and receipt['policy']['timeout_seconds']==300.0)
  result=ns['v12_direct_diagnostic'](mem,copy.deepcopy(spec['job']),legacy,history)
  check('direct retained JSON joins with fictional payloads '+str(sid),result['leader']==receipt['leader']and result['controls']==spec['controls'])
 preflight=mem.doc(ns['V12_G6_ANCHORS']['preflight']);receipt=mem.doc(native_receipt)
 check('G6 input map sizes3150/3114/3153',len(preflight['checked_inputs'])==3150 and len(recipe['exact_input_sha256'])==3114 and len(receipt['inputs'])==3153)
 check('G6 retained integer timeout600',type(receipt['policy']['timeout_seconds'])is int and receipt['policy']['timeout_seconds']==600)
 coll,out=ns['v12_generation6_collected_pair'](mem,copy.deepcopy(history['jobs'][8]),legacy,history)
 check('G6 exact three timed returns retained',[x['tool_result']['chunk_id']for x in [coll['start'],*coll['collections']]]==['b61bf2','656fe3','27611d'])
 check('G6 receipt interface is one exact archive worker',out['receipt_sha256']==native_receipt['sha256'])
 report={'schema':'persistent_string_promotion_v12_retained_json_interface_fixture_v1','checks_passed':len(checks),'checks':checks,'candidate_sha256':hashlib.sha256(source).hexdigest(),'checked_source_and_retained_json':checked,'fictional_raw_requests':requests,'fictional_payload_reader_used':True,'complete_input_integrity_verified':False,'actual_runtime_admission_performed':False,'payload_bytes_read_or_hashed':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
 raw=(json.dumps(report,indent=2,sort_keys=True)+'\n').encode()
 with(H/'metadata-interface-checks.json').open('xb')as f:f.write(raw)
 print(json.dumps({'checks':len(checks),'checked_metadata_files':len(checked),'fictional_raw_requests':len(requests),'report_sha256':hashlib.sha256(raw).hexdigest(),'full_port_complete':False}))
if __name__=='__main__':main()
