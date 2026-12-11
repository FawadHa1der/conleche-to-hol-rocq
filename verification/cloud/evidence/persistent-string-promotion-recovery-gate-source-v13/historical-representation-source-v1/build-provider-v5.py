"""Additive permanent metadata accounting; source generation only."""
import ast,hashlib
from pathlib import Path
H=Path(__file__).parent;s=(H/'provider.draft04.py').read_text();assert hashlib.sha256(s.encode()).hexdigest()=='7a3e24c6459db094a9be75b695b9e34c154b620fd09c38cc3d54ff06e0c0261e'
def rep(old,new):
 global s
 assert s.count(old)==1,old[:100];s=s.replace(old,new)
rep("historical-representation-source-v1/fixed-policy-v2.json'","historical-representation-source-v1/fixed-policy-v3.json'")
rep("POLICY_SHA='e1c16fc6c5b56ec9354fb255f3c7a4d1bc155e8030bf784f17b4eb573fce6c26'","POLICY_SHA='dc7b252af3f6ac806d88fc4dab8b9d67989a36c4ed0942001db8dcc2d4ce5e94'")
rep("self._policy_sha256=policy_sha256 or _sha(_canon(policy))","self._policy_sha256=policy_sha256 or _sha(_canon(policy));self._exports=[]")
rep("_need(self._phase is not None,'explicit reviewed phase required')","_need(self._phase is not None or name=='summary','explicit reviewed phase required')")
rep("    def accounting(self):",'''    def _owned_indexes(self):
        return (self._policy,self._pins,self._buffers,self._verified_g7,self._phases,self._exports)
    def _export(self,value):
        self._ready();_need(self._operation is not None and self._work==self._work_limit,'metadata export under charged work')
        _need(len(self._exports)<self._policy['provider_budget']['max_retained_metadata_exports'],'finite metadata exports per owner')
        _need(_object_bytes(self._owned_indexes(),self._index+self._work_limit)<=self._index-2*2**20,
              'permanent indexes reserve2MiB before bounded metadata cloning')
        metadata=_metadata(value,self._policy['provider_budget']['max_metadata_result_bytes'])
        _need(_object_bytes(metadata,self._work_limit)<=2*2**20,'bounded exported Python metadata graph')
        self._exports.append(metadata)
        _need(_object_bytes(self._owned_indexes(),self._index+self._work_limit)<=self._index,'all escaped metadata remains permanently charged')
        return metadata
    def accounting(self):''')
rep("'poisoned':self._poisoned,'active_operation':self._operation", "'retained_metadata_export_count':len(self._exports),'poisoned':self._poisoned,'active_operation':self._operation")
start=s.index('    def summary(self):');end=s.index('    def _parts(',start)
s=s[:start]+'''    def summary(self):
        try:
            self._owner._begin('summary');_need(self._owner._scope is None,'no summary while map scope is live')
            ordered={tag:{'maps':{k:phase['maps'][k]for k in sorted(phase['maps'])},'whole_maps':{k:phase['whole_maps'][k]for k in sorted(phase['whole_maps'])},
                          'whole_refs':dict(sorted(phase['whole_refs'].items())),'post_result_sha256':phase['post_result_sha256'],
                          'completed':phase['completed']}for tag,phase in sorted(self._owner._phases.items())}
            accounting=self._owner.accounting()
            accounting.update(operation_work_reserved_bytes=0,derived_whole_reserved_bytes=0,active_operation=None,
                              charged_bytes=self._owner._physical_bytes+self._owner._index,
                              retained_metadata_export_count=len(self._owner._exports)+1)
            metadata=self._owner._export({'schema':'promotion_v13_historical_representation_summary_v1','policy_sha256':self._owner._policy_sha256,
                          'g7_archive_verified':self._owner._verified_g7 is not None,'phases':ordered,'accounting':accounting,
                          'current_filesystem_identity':False,'usable_as_origin':False,'proof_acceptance':False,'full_port_complete':False})
            self._owner._finish();return metadata
        except BaseException:
            self._owner._poison();raise
''' +s[end:]
rep("for authority in spec['source_authorities']:self._owner._raw(authority)\n            logical=_pins(logical_captured_refs)","_need(self._owner._phases[self._owner._phase]['post_result_sha256']is None,'fixed post replay once per phase')\n            for authority in spec['source_authorities']:self._owner._raw(authority)\n            logical=_pins(logical_captured_refs)")
rep("metadata=_metadata(result,self._policy['provider_budget']['max_metadata_result_bytes'])", """metadata=self._owner._export(result)
            expected_result=_json(self._owner._raw(spec['expected_result']))
            _need(metadata==expected_result and _sha(_canon(metadata))==spec['expected_result_canonical_sha256'],'exact retained historical post result')""")
rep("captured=None;whole=None;result=None;post=None", "captured=None;whole=None;result=None;post=None;expected_result=None")
ast.parse(s)
with (H/'provider.draft05.py').open('x')as out:out.write(s)
print(hashlib.sha256(s.encode()).hexdigest())
