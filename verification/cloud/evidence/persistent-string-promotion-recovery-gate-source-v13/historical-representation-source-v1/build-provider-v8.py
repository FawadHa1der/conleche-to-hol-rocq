"""Final narrow phase/export and measured persistent-index guards."""
import ast,hashlib
from pathlib import Path
H=Path(__file__).parent;s=(H/'provider.draft07.py').read_text();assert hashlib.sha256(s.encode()).hexdigest()=='b03082255f370c925d9e6dfb298588d56e247e88f3f998e86c0f53b8727f2fc5'
def rep(old,new):
 global s
 assert s.count(old)==1,old[:100];s=s.replace(old,new)
rep("<=self._index-4*2**20,\n              'owned indexes leave4MiB for verified result, namespace, scope and phase summaries'", "<=self._index-3*2**20,\n              'owned indexes leave3MiB for bounded scope/cache/accounting and phase metadata'")
rep("<=owner._index-4*2**20,'permanent verifier namespace leaves reserved metadata/scope headroom'", "<=owner._index-3*2**20,'permanent verifier namespace leaves3MiB bounded metadata/scope headroom'")
rep("self._exports=[];self._accounting_exports=[]", "self._exports=[];self._accounting_exports=[];self._identity_exports=[]")
rep("self._phases,self._exports,self._accounting_exports,", "self._phases,self._exports,self._accounting_exports,self._identity_exports,")
rep("return {'same_physical_map_and_byte_objects':True,'policy_sha256':self._owner._policy_sha256,'proof_acceptance':False,'full_port_complete':False}", """_need(len(self._owner._identity_exports)<4,'finite reviewed physical identity rechecks')
        result={'same_physical_map_and_byte_objects':True,'policy_sha256':self._owner._policy_sha256,'proof_acceptance':False,'full_port_complete':False}
        self._owner._identity_exports.append(result);return result""")
rep("self._ready();_need(self._seen==set(self._represented),'every represented logical obligation must be visited')", "self._ready();self._owner._begin('finish_g7_map:'+self._tag)\n            _need(self._seen==set(self._represented),'every represented logical obligation must be visited')")
rep("_need(self._tag not in phase['maps']or phase['maps'][self._tag]==result,'phase map coverage cannot change')", "_need(self._tag not in phase['maps'],'G7 map once per reviewed phase')")
old="self._represented.clear();self._seen.clear();self._closed=True;self._owner._scope=None;return result";assert s.count(old)==2;s=s.replace(old,"self._represented.clear();self._seen.clear();self._closed=True;self._owner._scope=None;self._owner._finish();return result")
rep("self._ready();_need(self._seen==set(self._represented),'every represented whole map obligation visited')", "self._ready();self._owner._begin('finish_whole_map:'+self._tag)\n            _need(self._seen==set(self._represented),'every represented whole map obligation visited')")
rep("self._owner._verified_g7=_metadata(report,2**20);inventory=None;report=None", """metadata=_metadata(report,64*2**10)
        _need(_object_bytes(metadata,self._owner._work_limit)<=256*2**10,'bounded persistent G7 verification report')
        self._owner._verified_g7=metadata;inventory=None;report=None""")
rep("spec=contexts[operation_tag];_ref(source_ref);_need(source_ref==spec['source_record'],'exact map source record')", "spec=contexts[operation_tag];_need(operation_tag not in self._owner._phases[self._owner._phase]['maps'],'G7 map already completed in this phase')\n            _ref(source_ref);_need(source_ref==spec['source_record'],'exact map source record')")
rep("_need(_object_bytes(scope._represented)+_object_bytes(scope._seen)<2**20,'bounded live digest scope index')", """_need(_object_bytes(scope._represented)+max(4096,128*len(scope._represented)+2048)<2**20,'bounded represented map plus conservative seen-set growth/resize')
            _need(_object_bytes(self._owner._owned_indexes(),self._owner._index+self._owner._work_limit,self._owner._payload_ids)<=self._owner._index-2*2**20,
                  'permanent owner leaves1MiB live scope plus1MiB finite accounting reserve')""")
ast.parse(s)
with (H/'provider.draft08.py').open('x')as out:out.write(s)
print(hashlib.sha256(s.encode()).hexdigest())
