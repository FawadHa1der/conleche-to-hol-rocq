"""Bound all map encodings and metadata/factory lifetimes; source only."""
import ast,hashlib
from pathlib import Path
H=Path(__file__).parent;s=(H/'provider.draft06.py').read_text();assert hashlib.sha256(s.encode()).hexdigest()=='fdf08a442147ea00daf23217c9ab488911aa159d99230d60d09130dd8dda9ac1'
def rep(old,new):
 global s
 assert s.count(old)==1,old[:100];s=s.replace(old,new)
rep('from types import MappingProxyType','from types import MappingProxyType,FunctionType,CodeType')
rep("historical-representation-source-v1/fixed-policy-v3.json'","historical-representation-source-v1/fixed-policy-v4.json'")
rep("POLICY_SHA='dc7b252af3f6ac806d88fc4dab8b9d67989a36c4ed0942001db8dcc2d4ce5e94'","POLICY_SHA='de41922a25350051238bf6a196da734f0f357e28d9cc8497442f0bb1d24b4d43'")
rep('def _object_bytes(value,traversal_limit=64*2**20):','def _object_bytes(value,traversal_limit=64*2**20,ignored_payload_ids=frozenset()):')
rep("len(item)if type(item)is bytes else 0","len(item)if type(item)is bytes and identity in ignored_payload_ids else 0")
rep("elif type(item)in(list,tuple,set,frozenset):stack.extend(item)","""elif type(item)in(list,tuple,set,frozenset):stack.extend(item)
        elif type(item)is FunctionType:stack.extend((item.__code__,item.__defaults__,item.__kwdefaults__))
        elif type(item)is CodeType:stack.extend((item.co_consts,item.co_names,item.co_varnames,item.co_freevars,item.co_cellvars,item.co_code))""")
rep("_need(_object_bytes((policy,self._pins,self._buffers),self._index+self._work_limit)<=self._index-4*2**20,","self._payload_ids={id(raw)for raw in self._buffers.values()}\n        _need(_object_bytes((policy,self._pins,self._buffers,self._payload_ids),self._index+self._work_limit,self._payload_ids)<=self._index-4*2**20,")
rep("self._policy_sha256=policy_sha256 or _sha(_canon(policy));self._exports=[]","self._policy_sha256=policy_sha256 or _sha(_canon(policy));self._exports=[];self._accounting_exports=[]")
rep("self._phase is not None or name=='summary'", "self._phase is not None or name in ('summary','provider_factory')")
rep("return (self._policy,self._pins,self._buffers,self._verified_g7,self._phases,self._exports)","return (self._policy,self._pins,self._buffers,self._payload_ids,self._verified_g7,self._phases,self._exports,self._accounting_exports,\n                None if self._provider is None else self._provider._namespace_index)")
rep("_object_bytes(self._owned_indexes(),self._index+self._work_limit)<=self._index-2*2**20", "_object_bytes(self._owned_indexes(),self._index+self._work_limit,self._payload_ids)<=self._index-3*2**20")
rep("'permanent indexes reserve2MiB before bounded metadata cloning'", "'permanent indexes reserve2MiB metadata plus1MiB finite accounting before cloning'")
rep("_object_bytes(self._owned_indexes(),self._index+self._work_limit)<=self._index,'all escaped metadata remains permanently charged'", "_object_bytes(self._owned_indexes(),self._index+self._work_limit,self._payload_ids)<=self._index-2**20,'all escaped metadata plus finite accounting reserve remains permanently charged'")
rep("    def accounting(self):\n        return", "    def accounting(self):\n        _need(len(self._accounting_exports)<self._policy['provider_budget']['max_accounting_exports'],'finite accounting observations per owner')\n        result=")
rep("'retained_metadata_export_count':len(self._exports),'poisoned'", "'retained_metadata_export_count':len(self._exports),'retained_accounting_export_count':len(self._accounting_exports)+1,'poisoned'")
needle="'current_filesystem_identity_claimed':False,'proof_acceptance':False,'full_port_complete':False}\n\nclass _DigestScope:"
rep(needle,"""'current_filesystem_identity_claimed':False,'proof_acceptance':False,'full_port_complete':False}
        _need(_object_bytes(result,64*2**10)<=self._policy['provider_budget']['max_accounting_export_owned_bytes'],'bounded accounting graph')
        self._accounting_exports.append(result);return result

class _DigestScope:""")
rep("_need(type(owner)is _OperationBudget,'shared exact owner required');owner._idle();_need(owner._scope is None,'replacement provider cannot bypass live scope')", "_need(type(owner)is _OperationBudget,'shared exact owner required');owner._ready();_need(owner._operation in (None,'provider_factory')and owner._scope is None,'replacement provider cannot bypass live operation/scope')")
rep("self._owner=owner;self._policy=owner._policy;self._verify_archive=verify_archive;owner._provider=self", """self._owner=owner;self._policy=owner._policy;self._verify_archive=verify_archive
        self._namespace_index={k:v for k,v in verify_archive.__globals__.items()if k!='__builtins__'};owner._provider=self
        _need(_object_bytes(owner._owned_indexes(),owner._index+owner._work_limit,owner._payload_ids)<=owner._index-4*2**20,'permanent verifier namespace leaves reserved metadata/scope headroom')""")
rep("self._owner._begin('open_whole_map:'+str(operation_tag));_need(self._owner._scope is None,'one live historical map scope only')\n            contexts=self._policy['whole_map_contexts'];_need(type(operation_tag)is str and operation_tag in contexts,'closed whole-map operation tag')", "contexts=self._policy['whole_map_contexts'];_need(type(operation_tag)is str and operation_tag in contexts,'closed whole-map operation tag')\n            self._owner._begin('open_whole_map:'+operation_tag);_need(self._owner._scope is None,'one live historical map scope only')")
rep("mapping=_pins(logical_map)\n            _need(len(mapping)==spec['logical_map_entry_count']and _sha(_canon(mapping))==spec['logical_map_canonical_sha256'],'exact complete whole logical map')\n            record=_json(self._owner._raw(source_ref));_need(record[spec['source_field']]==mapping,'whole source record field equals map')", "record=_json(self._owner._raw(source_ref));mapping=_pins(logical_map)\n            _need(record[spec['source_field']]==mapping,'whole source record field equals map before encoding')\n            _need(len(mapping)==spec['logical_map_entry_count']and _sha(_canon(mapping))==spec['logical_map_canonical_sha256'],'exact complete whole logical map')")
rep("self._owner._begin('open_g7_map:'+str(operation_tag));_need(self._owner._scope is None,'one live digest scope only')\n            contexts=self._policy['G7']['map_contexts'];_need(type(operation_tag)is str and operation_tag in contexts,'closed G7 operation tag')", "contexts=self._policy['G7']['map_contexts'];_need(type(operation_tag)is str and operation_tag in contexts,'closed G7 operation tag')\n            self._owner._begin('open_g7_map:'+operation_tag);_need(self._owner._scope is None,'one live digest scope only')")
rep("mapping=_pins(logical_map);_need(len(mapping)==spec['logical_map_entry_count']and _sha(_canon(mapping))==spec['logical_map_canonical_sha256'],'exact complete canonical logical map')\n            record=_json(self._owner._raw(source_ref));_need(record[spec['source_field']]==mapping,'source record field differs from complete map')", "record=_json(self._owner._raw(source_ref));mapping=_pins(logical_map)\n            _need(record[spec['source_field']]==mapping,'source record field differs from complete map before encoding')\n            _need(len(mapping)==spec['logical_map_entry_count']and _sha(_canon(mapping))==spec['logical_map_canonical_sha256'],'exact complete canonical logical map')")
rep("logical=_pins(logical_captured_refs);physical=_pins(physical_captured_refs)\n            _need(len(logical)", """logical=_pins(logical_captured_refs);physical=_pins(physical_captured_refs)
            plan=_json(self._owner._raw(spec['capture_plan']));expected_map=dict(plan['input_refs'])
            for value in (spec['capture_plan'],spec['capture_plan_review'],spec['root_observation']):
                _need(value['path']not in expected_map or expected_map[value['path']]==value['sha256'],'fixed capture authority conflict')
                self._owner._raw(value);expected_map[value['path']]=value['sha256']
            _need(logical==expected_map,'fixed captured map equality before encoding')
            _need(len(logical)""")
rep("_need(capsule==fixed_capsule and _sha(_canon(capsule))==spec['capsule_canonical_sha256'],'exact fixed historical capsule')", "_need(_same(capsule,fixed_capsule)and _sha(_canon(fixed_capsule))==spec['capsule_canonical_sha256'],'exact fixed historical capsule')")
rep('def _path(value):', '''def _same(value,expected):
    if type(value)is not type(expected):return False
    if type(expected)is dict:return value.keys()==expected.keys()and all(type(k)is str and _same(value[k],v)for k,v in expected.items())
    if type(expected)is list:return len(value)==len(expected)and all(_same(a,b)for a,b in zip(value,expected))
    return value==expected

def _path(value):''')
rep("captured=None;whole=None;result=None;post=None;expected_result=None", "captured=None;whole=None;result=None;post=None;expected_result=None;expected_map=None;plan=None")
start=s.index("    namespace={'__name__':'_fixed_pure_stream_verifier'")
s=s[:start]+'''    namespace=None
    try:
        owner._begin('provider_factory')
        namespace={'__name__':'_fixed_pure_stream_verifier','__file__':value['path']}
        exec(compile(verifier_source_bytes,'<fixed-pure-stream-verifier>','exec',dont_inherit=True,optimize=0),namespace)
        provider=_Provider(owner,namespace['verify_archive']);owner._finish();return provider
    except BaseException:
        owner._poison(namespace);raise
'''
ast.parse(s)
with (H/'provider.draft07.py').open('x')as out:out.write(s)
print(hashlib.sha256(s.encode()).hexdigest())
