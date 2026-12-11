"""Additive source derivation only. No provider or payload execution."""
import ast,hashlib
from pathlib import Path
H=Path(__file__).parent
s=(H/'provider.draft03.py').read_text();assert hashlib.sha256(s.encode()).hexdigest()=='7755e47a5731da09a3d2caba1108c16fb9b9c66e196f2c1c0ff8b1f621e49fea'
def replace(old,new):
 global s
 assert s.count(old)==1,old[:100];s=s.replace(old,new)
replace("historical-representation-source-v1/fixed-policy.json'","historical-representation-source-v1/fixed-policy-v2.json'")
replace("POLICY_SHA='941e6ffd1ffec9e37ae9c1ec2bb4713dd1532971214f547ea3d6157f89becc55'","POLICY_SHA='e1c16fc6c5b56ec9354fb255f3c7a4d1bc155e8030bf784f17b4eb573fce6c26'")
insert='''class _WholeMapScope:
    """One closed source/map authority; only its represented whole is witnessed."""
    def __init__(self,provider,tag,spec):
        self._provider=provider;self._owner=provider._owner;self._tag=tag;self._spec=spec;self._closed=False
        self._represented=dict(spec['represented_refs']);self._seen=set()
    def _ready(self):
        self._owner._ready();_need(not self._closed and self._owner._scope is self,'closed or replaced whole-map scope')
    @property
    def represented_refs(self):
        self._ready();return MappingProxyType(self._represented)
    def file(self,path,sha256):
        try:
            self._ready();_path(path);_digest(sha256)
            _need(self._represented.get(path)==sha256 and path not in self._seen,'whole belongs to exact map and is visited once')
            _need(self._owner._phases[self._owner._phase]['whole_refs'].get(path)==sha256,'whole parts authenticated in this phase')
            self._seen.add(path)
            return {'schema':'promotion_v13_historical_whole_digest_witness_v1','operation_tag':self._tag,
                    'source_record':dict(self._spec['source_record']),'logical_map_sha256':self._spec['logical_map_canonical_sha256'],
                    'logical_ref':{'path':path,'sha256':sha256},'bytes':self._provider._policy['whole_representations'][path]['whole']['bytes'],
                    'ordered_parts_verified':True,'concatenated_whole_digest_verified':True,'current_filesystem_identity':False,
                    'usable_as_origin':False,'proof_acceptance':False,'full_port_complete':False}
        except BaseException:
            self._owner._poison(self);raise
    def reader(self,physical_reader):
        self._ready();return HistoricalReader(self,physical_reader)
    def finish(self):
        try:
            self._ready();_need(self._seen==set(self._represented),'every represented whole map obligation visited')
            result={'schema':'promotion_v13_historical_whole_map_coverage_v1','policy_sha256':self._owner._policy_sha256,
                    'operation_tag':self._tag,'source_record':dict(self._spec['source_record']),
                    'logical_map_sha256':self._spec['logical_map_canonical_sha256'],
                    'represented_pairs_sha256':_sha(_canon(self._represented)),'represented_count':len(self._represented),
                    'complete_represented_coverage':True,'proof_acceptance':False,'full_port_complete':False}
            phase=self._owner._phases[self._owner._phase]
            _need(self._tag not in phase['whole_maps'],'whole map once per reviewed phase')
            phase['whole_maps'][self._tag]=result
            self._represented.clear();self._seen.clear();self._closed=True;self._owner._scope=None;return result
        except BaseException:
            self._owner._poison(self);raise

'''
replace('class _Provider:\n',insert+'class _Provider:\n')
replace("self._owner._phases[phase_tag]={'maps':{},'whole_refs':{},'post_result_sha256':None,'completed':False};self._owner._phase=phase_tag", """self._owner._phases[phase_tag]={'maps':{},'whole_maps':{},'whole_refs':{},'post_result_sha256':None,'completed':False};self._owner._phase=phase_tag
        try:
            self._owner._begin('authenticate_fixed_whole_projection')
            for path,spec in sorted(self._policy['whole_representations'].items()):
                parts,whole=self._parts(path,spec['whole']['sha256']);parts=None
                self._owner._phases[phase_tag]['whole_refs'][path]=whole['sha256']
            self._owner._finish()
        except BaseException:
            self._owner._poison();raise""")
replace("'complete seven-map and fixed-post coverage before phase completion')", """'complete seven-map and fixed-post coverage before phase completion')
            expected={tag for tag,spec in self._policy['whole_map_contexts'].items()if self._owner._phase in spec['required_phases']}
            _need(set(phase['whole_maps'])==expected,'exact whole-map phase coverage')
            _need(phase['whole_refs']=={p:s['whole']['sha256']for p,s in self._policy['whole_representations'].items()},'both whole representations authenticated')""")
replace("ordered={tag:{'maps':{k:phase['maps'][k]for k in sorted(phase['maps'])},'whole_refs':dict(sorted(phase['whole_refs'].items())),", "ordered={tag:{'maps':{k:phase['maps'][k]for k in sorted(phase['maps'])},'whole_maps':{k:phase['whole_maps'][k]for k in sorted(phase['whole_maps'])},'whole_refs':dict(sorted(phase['whole_refs'].items())),")
start=s.index('    def whole_file(');end=s.index('    def _ensure_g7(',start)
s=s[:start]+'''    def open_whole_map(self,operation_tag,source_ref,logical_map):
        try:
            self._owner._begin('open_whole_map:'+str(operation_tag));_need(self._owner._scope is None,'one live historical map scope only')
            contexts=self._policy['whole_map_contexts'];_need(type(operation_tag)is str and operation_tag in contexts,'closed whole-map operation tag')
            spec=contexts[operation_tag];_need(self._owner._phase in spec['required_phases'],'whole map belongs to this reviewed phase')
            _need(operation_tag not in self._owner._phases[self._owner._phase]['whole_maps'],'whole map already completed')
            _ref(source_ref);_need(source_ref==spec['source_record'],'exact whole-map source record')
            mapping=_pins(logical_map)
            _need(len(mapping)==spec['logical_map_entry_count']and _sha(_canon(mapping))==spec['logical_map_canonical_sha256'],'exact complete whole logical map')
            record=_json(self._owner._raw(source_ref));_need(record[spec['source_field']]==mapping,'whole source record field equals map')
            for authority in spec['source_authorities']:self._owner._raw(authority)
            selected={p:h for p,h in mapping.items()if p in self._policy['whole_representations']}
            _need(selected==spec['represented_refs'],'exact represented whole subset')
            scope=_WholeMapScope(self,operation_tag,spec);self._owner._scope=scope
            mapping=None;record=None;selected=None;self._owner._finish();return scope
        except BaseException:
            self._owner._poison();raise
''' +s[end:]
replace("spec=self._policy['fixed_post_replay'];whole_spec=self._policy['whole_representations'][spec['whole_path']]['whole']", "spec=self._policy['fixed_post_replay'];whole_spec=self._policy['whole_representations'][spec['whole_path']]['whole']")
replace("logical=_pins(logical_captured_refs);physical=_pins(physical_captured_refs)","for authority in spec['source_authorities']:self._owner._raw(authority)\n            logical=_pins(logical_captured_refs);physical=_pins(physical_captured_refs)")
start=s.index('class HistoricalReader:');end=s.index('\ndef create_owner(',start)
s=s[:start]+'''class HistoricalReader:
    """Explicit closed whole-map scope; other observations delegate unchanged."""
    def __init__(self,scope,physical_reader):
        _need(type(scope)is _WholeMapScope,'exact reviewed closed whole-map scope');scope._ready()
        self._scope=scope;self._provider=scope._provider;self._physical=physical_reader
    def _physical_ref(self,path,expected):
        self._scope._ready();path=_path(str(path));owner=self._provider._owner
        expected=expected or owner._pins.get(path);owner._raw({'path':path,'sha256':expected});return path,expected
    def raw(self,value):
        _ref(value);self._physical_ref(value['path'],value['sha256']);return self._physical.raw(value)
    def doc(self,value):
        _ref(value);self._physical_ref(value['path'],value['sha256']);return self._physical.doc(value)
    def file(self,path,expected=None):
        self._scope._ready();path=_path(str(path))
        if path in self._provider._policy['whole_representations']:
            _need(expected is not None,'whole requires explicit exact digest');self._scope.file(path,expected);return expected
        path,expected=self._physical_ref(path,expected);return self._physical.file(path,expected)
    def read(self,path,expected=None):
        path,expected=self._physical_ref(path,expected);return self._physical.read(path,expected)
    def lines(self,path,expected=None):
        path,expected=self._physical_ref(path,expected);return self._physical.lines(path,expected)
    def json(self,path,expected=None):
        path,expected=self._physical_ref(path,expected);return self._physical.json(path,expected)
    def bind(self,path,expected,**kwargs):
        self._scope._ready();path=_path(str(path))
        if path in self._provider._policy['whole_representations']:
            _need(set(kwargs)<={'retain','gate'}and 'retain'in kwargs and type(kwargs['retain'])is bool and type(kwargs.get('gate',False))is bool,
                  'explicit closed whole bind flags')
            _need(kwargs['retain']is False and kwargs.get('gate',False)is False,'no retained/gate bytes for whole')
            self._scope.file(path,expected);return None
        path,expected=self._physical_ref(path,expected);return self._physical.bind(path,expected,**kwargs)
''' +s[end:]
ast.parse(s)
with (H/'provider.draft04.py').open('x')as out:out.write(s)
print(hashlib.sha256(s.encode()).hexdigest())
