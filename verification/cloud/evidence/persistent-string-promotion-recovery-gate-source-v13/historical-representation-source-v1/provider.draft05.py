"""Pure closed historical representations; no filesystem or process operations.

Public factories bind the exact fixed policy and streaming verifier. Private
generic classes exist for owned tiny source fixtures, not caller-selected policy.
"""
import hashlib
import json
import math
import re
import sys
from pathlib import PurePosixPath
from types import MappingProxyType

POLICY_PATH='/workspace/conleche-to-hol-rocq/verification/cloud/evidence/persistent-string-promotion-recovery-gate-source-v13/historical-representation-source-v1/fixed-policy-v3.json'
POLICY_SHA='dc7b252af3f6ac806d88fc4dab8b9d67989a36c4ed0942001db8dcc2d4ce5e94'
VERIFIER_SHA='4885f3d5528ffae7a1d2df19ec4b14270977c63fe1e24911ee72ba8f35127f48'
POST_SHA='35d7fcf77065485df9bb0fdafe6b265b5a1253331096b0da6e79168e147227c3'
PHASES=frozenset(('materializer.prepare','materializer.validate','guard.validate'))

def _need(value,message):
    if not value:raise ValueError(message)

def _sha(raw):return hashlib.sha256(raw).hexdigest()

def _canon(value):return json.dumps(value,sort_keys=True,separators=(',',':'),allow_nan=False).encode()

def _path(value):
    _need(type(value)is str and 0<len(value)<=4096 and value.startswith('/')and
          str(PurePosixPath(value))==value and '..'not in PurePosixPath(value).parts,'canonical bounded absolute path')
    return value

def _digest(value):
    _need(type(value)is str and re.fullmatch('[0-9a-f]{64}',value)is not None,'exact SHA256')
    return value

def _ref(value):
    _need(type(value)is dict and set(value)=={'path','sha256'},'closed descriptor')
    _path(value['path']);_digest(value['sha256']);return value

def _pins(value,limit=16384):
    _need(type(value)is dict and 0<len(value)<=limit,'finite nonempty exact physical or logical map')
    chars=0
    for path,sha in value.items():
        _path(path);_digest(sha);chars+=6*len(path)+len(sha)+8
        _need(chars<=32*2**20,'bounded canonical map encoding')
    return dict(value)

def _json(raw):
    _need(type(raw)is bytes and len(raw)<=16*2**20,'bounded physical JSON bytes')
    def pairs(items):
        result={}
        for key,value in items:
            _need(key not in result,'duplicate JSON key');result[key]=value
        return result
    def number(value):
        result=float(value);_need(math.isfinite(result),'finite JSON number');return result
    def reject(value):raise ValueError('nonfinite JSON constant')
    return json.loads(raw,object_pairs_hook=pairs,parse_float=number,parse_constant=reject)

def _metadata(value,limit):
    """Copy bounded JSON-only metadata; reject bytes and exotic alias objects."""
    nodes=0;estimated=0
    def clone(item,depth=0):
        nonlocal nodes,estimated
        nodes+=1;_need(nodes<=100000 and depth<=64,'bounded metadata graph')
        kind=type(item)
        if item is None or kind is bool:estimated+=5;result=item
        elif kind is int:
            _need(-2**63<=item<2**63,'bounded metadata integer');estimated+=21;result=item
        elif kind is float:
            _need(math.isfinite(item),'finite metadata float');estimated+=32;result=item
        elif kind is str:
            _need(len(item)<=limit,'bounded metadata string');estimated+=6*len(item)+2;result=item
        elif kind is list:
            estimated+=2+len(item);result=[clone(v,depth+1)for v in item]
        elif kind is dict:
            estimated+=2+2*len(item);result={}
            for key,val in item.items():
                _need(type(key)is str,'JSON metadata string key');key=clone(key,depth+1);result[key]=clone(val,depth+1)
        else:raise ValueError('byte or non-JSON object cannot escape replay')
        _need(estimated<=limit,'bounded metadata result encoding');return result
    result=clone(value);_need(len(_canon(result))<=limit,'bounded metadata result');return result

def _object_bytes(value,traversal_limit=64*2**20):
    """Exact Python object sizing of owned indexes, excluding charged payloads."""
    seen=set();stack=[value];total=0
    while stack:
        item=stack.pop();identity=id(item)
        if identity in seen:continue
        seen.add(identity);_need(len(seen)<=500000,'bounded index object graph')
        total+=sys.getsizeof(item)-(len(item)if type(item)is bytes else 0)
        if type(item)is dict:stack.extend(item.keys());stack.extend(item.values())
        elif type(item)in(list,tuple,set,frozenset):stack.extend(item)
        _need(total+2*(sys.getsizeof(seen)+sys.getsizeof(stack))<=traversal_limit,'owned objects plus conservative seen/stack resize peak exceed work reservation')
    return total

def _physical_preflight(pins,buffers,index_reserve,work_reserve):
    _need(type(pins)is dict and type(buffers)is dict and len(pins)==len(buffers)and 0<len(pins)<=16384,'complete bounded physical map')
    total=0
    for path,raw in buffers.items():
        _need(type(path)is str and path in pins and type(raw)is bytes and len(raw)<=256*2**20,'bounded immutable physical buffers')
        total+=len(raw);_need(total+index_reserve+work_reserve<=2**31,'construction physical+index+work reservation before allocation')
    return total

class _OperationBudget:
    def __init__(self,pins,buffers,policy,policy_sha256=None):
        index_reserve=policy['provider_budget']['permanent_index_reserve_bytes'];work_reserve=policy['provider_budget']['operation_work_reserve_bytes']
        _need(type(index_reserve)is int and type(work_reserve)is int and index_reserve>=4*2**20 and work_reserve>=4*2**20,'bounded construction reservations')
        _physical_preflight(pins,buffers,index_reserve,work_reserve)
        self._policy=policy;self._pins=_pins(pins)
        _need(type(buffers)is dict and set(buffers)==set(pins),'all physical buffers and pins required')
        limits=policy['physical_limits'];_need(limits=={'max_files':16384,'max_leaf_bytes':256*2**20,'max_total_bytes':2**31},'unchanged physical caps')
        _need(len(buffers)<=limits['max_files'],'physical file cap')
        self._buffers={};total=0
        for path,raw in buffers.items():
            _need(type(raw)is bytes and len(raw)<=limits['max_leaf_bytes'],'immutable bounded physical leaf')
            total+=len(raw);_need(total<=limits['max_total_bytes'],'physical aggregate byte cap')
            _need(_sha(raw)==pins[path],'physical buffer differs from authenticated pin')
            self._buffers[path]=raw
        required=_pins(policy['required_physical_base'])
        _need(all(self._pins.get(p)==h for p,h in required.items()),'complete fixed physical baseline')
        _need(not(set(policy['whole_representations'])&set(self._pins)),'two logical whole leaves cannot remain physical pins')
        self._physical_bytes=total;self._index=policy['provider_budget']['permanent_index_reserve_bytes']
        self._work_limit=policy['provider_budget']['operation_work_reserve_bytes']
        _need(type(self._index)is int and type(self._work_limit)is int and self._index>0 and self._work_limit>0,'positive fixed work/index reservations')
        _need(_object_bytes((policy,self._pins,self._buffers),self._index+self._work_limit)<=self._index-4*2**20,
              'owned indexes leave4MiB for verified result, namespace, scope and phase summaries')
        _need(total+self._index<=limits['max_total_bytes'],'physical plus owned indexes exceed aggregate')
        self._poisoned=False;self._operation=None;self._scope=None;self._work=0;self._derived_charge=0
        self._derived=None;self._held=[];self._verified_g7=None;self._provider=None;self._phase=None;self._phases={}
        self._policy_sha256=policy_sha256 or _sha(_canon(policy));self._exports=[]
    def _ready(self):_need(not self._poisoned,'shared operation owner permanently poisoned')
    def _idle(self):
        self._ready();_need(self._operation is None,'one active provider operation only')
    def _begin(self,name,derived=0):
        self._idle();_need(self._phase is not None or name=='summary','explicit reviewed phase required');_need(type(derived)is int and 0<=derived<=256*2**20,'bounded derived whole reservation')
        _need(self._physical_bytes+self._index+self._work_limit+derived<=2**31,'physical+index+work+derived exceeds unchanged2GiB')
        _need(self._derived is None and self._derived_charge==0,'previous derived whole still owned')
        self._operation=name;self._work=self._work_limit;self._derived_charge=derived
    def _poison(self,*held):
        self._poisoned=True;self._held.extend(held)
    def _finish(self):
        self._ready();_need(self._operation is not None and self._derived is None,'release only after derived aliases removed')
        self._work=0;self._derived_charge=0;self._operation=None
    def _raw(self,value):
        self._ready();_ref(value);path=value['path']
        _need(path not in self._policy['whole_representations'],'logical whole raw/doc outside fixed replay forbidden')
        _need(self._pins.get(path)==value['sha256'],'physical descriptor not retained')
        raw=self._buffers[path];_need(_sha(raw)==value['sha256'],'retained physical digest differs');return raw
    def _owned_indexes(self):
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
    def accounting(self):
        return {'schema':'promotion_v13_shared_operation_budget_accounting_v1','physical_file_count':len(self._pins),'physical_bytes':self._physical_bytes,'index_reserved_bytes':self._index,
                'operation_work_reserved_bytes':self._work,'derived_whole_reserved_bytes':self._derived_charge,
                'charged_bytes':self._physical_bytes+self._index+self._work+self._derived_charge,
                'retained_metadata_export_count':len(self._exports),'poisoned':self._poisoned,'active_operation':self._operation,'active_scope':None if self._scope is None else self._scope._tag,
                'active_phase':self._phase,'completed_phases':sorted(k for k,v in self._phases.items()if v.get('completed')is True),
                'current_filesystem_identity_claimed':False,'proof_acceptance':False,'full_port_complete':False}

class _DigestScope:
    def __init__(self,provider,tag,spec):
        self._provider=provider;self._owner=provider._owner;self._tag=tag;self._spec=spec;self._closed=False
        selected=provider._policy['G7']['selected_logical_obligations']
        self._represented={p:selected[p]['sha256']for p in spec['selected_paths']};self._seen=set()
    def _ready(self):
        self._owner._ready();_need(not self._closed and self._owner._scope is self,'closed or replaced digest scope')
    @property
    def represented_refs(self):
        self._ready();return MappingProxyType(self._represented)
    def file(self,path,sha256):
        try:
            self._ready();_path(path);_digest(sha256)
            _need(self._represented.get(path)==sha256 and path not in self._seen,'exact represented obligation visited once')
            _need(self._owner._verified_g7 is not None,'no witness before full archive verification')
            self._seen.add(path);entry=self._provider._policy['G7']['selected_logical_obligations'][path]
            return {'schema':'promotion_v13_historical_member_digest_witness_v1','operation_tag':self._tag,'logical_ref':{'path':path,'sha256':sha256},
                    'bytes':entry['bytes'],'member':entry['member'],'archive':dict(self._provider._policy['G7']['archive']),
                    'complete_archive_verified':True,'current_filesystem_identity':False,'usable_as_origin':False,'proof_acceptance':False,'full_port_complete':False}
        except BaseException:
            self._owner._poison(self);raise
    def finish(self):
        try:
            self._ready();_need(self._seen==set(self._represented),'every represented logical obligation must be visited')
            result={'schema':'promotion_v13_historical_map_coverage_v1','policy_sha256':self._owner._policy_sha256,'operation_tag':self._tag,
                    'source_record':dict(self._spec['source_record']),'logical_map_sha256':self._spec['logical_map_canonical_sha256'],
                    'represented_pairs_sha256':_sha(_canon(self._represented)),'represented_count':len(self._represented),
                    'complete_represented_coverage':True,'proof_acceptance':False,'full_port_complete':False}
            phase=self._owner._phases[self._owner._phase]
            _need(self._tag not in phase['maps']or phase['maps'][self._tag]==result,'phase map coverage cannot change')
            phase['maps'][self._tag]=result
            self._represented.clear();self._seen.clear();self._closed=True;self._owner._scope=None;return result
        except BaseException:
            self._owner._poison(self);raise

class _WholeMapScope:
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

class _Provider:
    def __init__(self,owner,verify_archive):
        _need(type(owner)is _OperationBudget,'shared exact owner required');owner._idle();_need(owner._scope is None,'replacement provider cannot bypass live scope')
        _need(owner._provider is None,'one provider instance per shared owner')
        self._owner=owner;self._policy=owner._policy;self._verify_archive=verify_archive;owner._provider=self
    def assert_same_physical_map(self,pins,buffers):
        self._owner._idle();_need(self._owner._scope is None and self._owner._provider is self,'exact idle owner/provider identity')
        _need(type(pins)is dict and pins==self._owner._pins and type(buffers)is dict and set(buffers)==set(pins),
              'reused provider exact immutable physical pins')
        _need(all(buffers[p]is self._owner._buffers[p]for p in pins),'reused provider exact byte-object identities')
        return {'same_physical_map_and_byte_objects':True,'policy_sha256':self._owner._policy_sha256,'proof_acceptance':False,'full_port_complete':False}
    def begin_phase(self,phase_tag):
        self._owner._idle();_need(self._owner._scope is None and self._owner._phase is None,'previous phase must be fully closed')
        _need(type(phase_tag)is str and phase_tag in PHASES and phase_tag not in self._owner._phases,'closed phase once per owner')
        if not self._owner._phases:_need(phase_tag in ('materializer.prepare','guard.validate'),'initial reviewed phase')
        else:_need(set(self._owner._phases)=={'materializer.prepare'}and self._owner._phases['materializer.prepare']['completed']is True and phase_tag=='materializer.validate','only exact prepared-context continuation')
        self._owner._phases[phase_tag]={'maps':{},'whole_maps':{},'whole_refs':{},'post_result_sha256':None,'completed':False};self._owner._phase=phase_tag
        try:
            self._owner._begin('authenticate_fixed_whole_projection')
            for path,spec in sorted(self._policy['whole_representations'].items()):
                parts,whole=self._parts(path,spec['whole']['sha256']);parts=None
                self._owner._phases[phase_tag]['whole_refs'][path]=whole['sha256']
            self._owner._finish()
        except BaseException:
            self._owner._poison();raise
    def finish_phase(self):
        try:
            self._owner._idle();_need(self._owner._scope is None and self._owner._phase is not None,'closed scope and live phase')
            phase=self._owner._phases[self._owner._phase]
            _need(set(phase['maps'])==set(self._policy['G7']['map_contexts'])and phase['post_result_sha256']is not None,
                  'complete seven-map and fixed-post coverage before phase completion')
            expected={tag for tag,spec in self._policy['whole_map_contexts'].items()if self._owner._phase in spec['required_phases']}
            _need(set(phase['whole_maps'])==expected,'exact whole-map phase coverage')
            _need(phase['whole_refs']=={p:s['whole']['sha256']for p,s in self._policy['whole_representations'].items()},'both whole representations authenticated')
            phase['completed']=True;self._owner._phase=None;return self.summary()
        except BaseException:
            self._owner._poison();raise
    def summary(self):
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
    def _parts(self,path,sha256):
        _path(path);_digest(sha256);representations=self._policy['whole_representations']
        _need(path in representations,'only two fixed historical whole descriptors')
        spec=representations[path];whole=spec['whole'];_need(whole['path']==path and whole['sha256']==sha256,'exact whole descriptor')
        _need(type(whole['bytes'])is int and 0<whole['bytes']<=256*2**20,'bounded whole length')
        total=0;hashed=hashlib.sha256();seen=set();parts=[]
        for part in spec['parts']:
            _need(type(part)is dict and set(part)=={'path','sha256','bytes'},'closed ordered part descriptor')
            size=part['bytes'];_need(type(size)is int and size==min(48*2**20,whole['bytes']-total)and 0<size<=50*2**20,'exact ordered48MiB parts')
            _need(part['path']not in seen,'duplicate part path');seen.add(part['path'])
            raw=self._owner._raw({k:part[k]for k in ('path','sha256')});_need(len(raw)==size,'exact physical part length')
            hashed.update(raw);total+=size;parts.append(raw)
        _need(total==whole['bytes']and hashed.hexdigest()==whole['sha256'],'parts do not reconstruct exact whole digest/length')
        return parts,whole
    def open_whole_map(self,operation_tag,source_ref,logical_map):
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
    def _ensure_g7(self):
        if self._owner._verified_g7 is not None:return
        policy=self._policy['G7'];before_raw=self._owner._raw(policy['inventory_before']);after_raw=self._owner._raw(policy['inventory_after'])
        _need(before_raw==after_raw,'accepted inventory pair differs')
        inventory=_json(before_raw);_need(type(inventory)is dict,'closed inventory mapping')
        _need(_object_bytes(inventory,self._owner._work_limit)+8*2**20<=self._owner._work_limit,'inventory plus streaming/index/JSON traversal workspace exceed reserved work')
        archive=self._owner._raw({k:policy['archive'][k]for k in ('path','sha256')})
        report=self._verify_archive(archive,inventory,policy['stream_policy'])
        _need(report['single_gzip_envelope_crc_size_eof_verified']is True and report['complete_member_metadata_and_sha256_verified']is True and
              report['member_payload_cache_bytes']==0 and report['archive_or_member_bytes_returned']is False,'full bounded archive verification required')
        for path,value in policy['selected_logical_obligations'].items():
            row=inventory.get(value['member'])
            _need(type(row)is dict and row['kind']=='file'and row['path']==path and row['sha256']==value['sha256']and row['size']==value['bytes'],
                  'exact selected member logical path/digest/size')
        self._owner._verified_g7=_metadata(report,2**20);inventory=None;report=None
    def open_g7_map(self,operation_tag,source_ref,logical_map):
        try:
            self._owner._begin('open_g7_map:'+str(operation_tag));_need(self._owner._scope is None,'one live digest scope only')
            contexts=self._policy['G7']['map_contexts'];_need(type(operation_tag)is str and operation_tag in contexts,'closed G7 operation tag')
            spec=contexts[operation_tag];_ref(source_ref);_need(source_ref==spec['source_record'],'exact map source record')
            mapping=_pins(logical_map);_need(len(mapping)==spec['logical_map_entry_count']and _sha(_canon(mapping))==spec['logical_map_canonical_sha256'],'exact complete canonical logical map')
            record=_json(self._owner._raw(source_ref));_need(record[spec['source_field']]==mapping,'source record field differs from complete map')
            if 'derived_union_authority'in spec:
                authority=spec['derived_union_authority'];recipe=_json(self._owner._raw(authority['recipe']));preflight=_json(self._owner._raw(authority['preflight']));derived={}
                components=[recipe['exact_input_sha256'],preflight['checked_inputs'],{authority[k]['path']:authority[k]['sha256']for k in ('root_source','launcher','launch_start','preflight','group_absence')}]
                for component in components:
                    for p,h in component.items():_need(p not in derived or derived[p]==h,'derived map conflict');derived[p]=h
                _need(len(derived)==authority['expected_union_count']and derived==mapping,'complete derived archive input authority')
            self._ensure_g7();scope=_DigestScope(self,operation_tag,spec)
            _need(_object_bytes(scope._represented)+_object_bytes(scope._seen)<2**20,'bounded live digest scope index')
            self._owner._scope=scope
            record=None;mapping=None;recipe=None;preflight=None;derived=None;components=None
            self._owner._finish();return scope
        except BaseException:
            self._owner._poison();raise
    def fixed_post_replay(self,capsule,physical_captured_refs,logical_captured_refs):
        captured=None;whole=None;post=None
        try:
            spec=self._policy['fixed_post_replay'];whole_spec=self._policy['whole_representations'][spec['whole_path']]['whole']
            self._owner._begin(spec['operation_tag'],whole_spec['bytes']);_need(self._owner._scope is None,'fixed replay cannot overlap digest scope')
            _need(self._owner._phases[self._owner._phase]['post_result_sha256']is None,'fixed post replay once per phase')
            for authority in spec['source_authorities']:self._owner._raw(authority)
            logical=_pins(logical_captured_refs);physical=_pins(physical_captured_refs)
            _need(len(logical)==spec['logical_captured_map_count']and _sha(_canon(logical))==spec['logical_captured_map_canonical_sha256'],'exact historical complete captured map')
            _need(logical.get(whole_spec['path'])==whole_spec['sha256']and physical=={p:h for p,h in logical.items()if p!=whole_spec['path']},'omit only exact failed whole from physical capture')
            fixed_capsule=_json(self._owner._raw(spec['capsule_ref']))
            _need(capsule==fixed_capsule and _sha(_canon(capsule))==spec['capsule_canonical_sha256'],'exact fixed historical capsule')
            _need(capsule['refs']['root_evidence_observation']==spec['root_observation'],'exact fixed root observation')
            captured={p:self._owner._raw({'path':p,'sha256':h})for p,h in physical.items()}
            parts,descriptor=self._parts(whole_spec['path'],whole_spec['sha256'])
            whole=b''.join(parts);parts=None
            self._owner._derived=whole
            _need(type(whole)is bytes and len(whole)==descriptor['bytes']and _sha(whole)==descriptor['sha256'],'one real reconstructed whole buffer')
            captured[whole_spec['path']]=whole
            post_source=self._owner._raw(spec['source']);_need(_sha(post_source)==spec['source']['sha256'],'exact fixed post source bytes')
            post={'__name__':'_fixed_historical_post_replay','__file__':spec['source']['path']}
            exec(compile(post_source,'<fixed-pinned-historical-post>','exec',dont_inherit=True,optimize=0),post)
            result=post['validate'](capsule,captured)
            _need(type(result)is dict and result.get('schema')==spec['expected_result_schema'],'fixed post result schema')
            metadata=self._owner._export(result)
            expected_result=_json(self._owner._raw(spec['expected_result']))
            _need(metadata==expected_result and _sha(_canon(metadata))==spec['expected_result_canonical_sha256'],'exact retained historical post result')
            _need(metadata.get('proof_acceptance')is False and metadata.get('full_port_complete')is False,'post replay cannot grant proof acceptance')
            # Only the fixed validator ran. Its local aliases ended on normal
            # return; metadata contains no bytes. Remove our sole captured entry.
            _need(captured.pop(whole_spec['path'])is whole,'sole owned captured whole alias')
            phase=self._owner._phases[self._owner._phase];phase['post_result_sha256']=_sha(_canon(metadata));phase['whole_refs'][whole_spec['path']]=whole_spec['sha256']
            captured=None;whole=None;result=None;post=None;expected_result=None
            self._owner._derived=None;self._owner._finish();return metadata
        except BaseException:
            # The traceback may retain callback locals/captured aliases. Keep
            # the same owned buffer and reservation until the owner is discarded.
            self._owner._poison(captured,whole,post);raise

class HistoricalReader:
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

def create_owner(physical_pins,physical_buffers):
    _need(type(physical_pins)is dict and type(physical_buffers)is dict,'explicit complete physical inputs')
    _physical_preflight(physical_pins,physical_buffers,16*2**20,48*2**20)
    _need(physical_pins.get(POLICY_PATH)==POLICY_SHA,'fixed real policy pin required')
    raw=physical_buffers.get(POLICY_PATH);_need(type(raw)is bytes and _sha(raw)==POLICY_SHA,'fixed real policy bytes required')
    policy=_json(raw)
    _need(policy['schema']=='promotion_v13_closed_historical_representation_policy_v1'and policy['status']=='HELD_SOURCE_ONLY','closed source policy')
    _need(policy['G7']['verifier_source']['sha256']==VERIFIER_SHA and policy['fixed_post_replay']['source']['sha256']==POST_SHA,'fixed real verifier/post sources')
    return _OperationBudget(physical_pins,physical_buffers,policy,POLICY_SHA)

def make_provider(owner,verifier_source_bytes):
    _need(type(owner)is _OperationBudget,'exact shared owner');owner._idle();_need(owner._scope is None,'shared live scope cannot be bypassed')
    value=owner._policy['G7']['verifier_source'];_need(value['sha256']==VERIFIER_SHA,'fixed real verifier binding')
    authenticated=owner._raw(value)
    _need(type(verifier_source_bytes)is bytes and verifier_source_bytes==authenticated and _sha(verifier_source_bytes)==VERIFIER_SHA,'fixed real verifier bytes')
    if owner._provider is not None:return owner._provider
    namespace={'__name__':'_fixed_pure_stream_verifier','__file__':value['path']}
    exec(compile(verifier_source_bytes,'<fixed-pure-stream-verifier>','exec',dont_inherit=True,optimize=0),namespace)
    return _Provider(owner,namespace['verify_archive'])
