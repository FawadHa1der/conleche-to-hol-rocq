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

POLICY_PATH='/workspace/conleche-to-hol-rocq/verification/cloud/evidence/persistent-string-promotion-recovery-gate-source-v13/historical-representation-source-v1/fixed-policy.json'
POLICY_SHA='941e6ffd1ffec9e37ae9c1ec2bb4713dd1532971214f547ea3d6157f89becc55'
VERIFIER_SHA='4885f3d5528ffae7a1d2df19ec4b14270977c63fe1e24911ee72ba8f35127f48'
POST_SHA='35d7fcf77065485df9bb0fdafe6b265b5a1253331096b0da6e79168e147227c3'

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
        _need(chars<=8*2**20,'bounded canonical map encoding')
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

def _object_bytes(value):
    """Exact Python object sizing of owned indexes, excluding charged payloads."""
    seen=set();stack=[value];total=0
    while stack:
        item=stack.pop();identity=id(item)
        if identity in seen:continue
        seen.add(identity);_need(len(seen)<=500000,'bounded index object graph')
        total+=sys.getsizeof(item)-(len(item)if type(item)is bytes else 0)
        if type(item)is dict:stack.extend(item.keys());stack.extend(item.values())
        elif type(item)in(list,tuple,set,frozenset):stack.extend(item)
    return total

class _OperationBudget:
    def __init__(self,pins,buffers,policy):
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
        _need(_object_bytes((policy,self._pins,self._buffers))<=self._index,'owned physical/policy indexes exceed reservation')
        _need(total+self._index<=limits['max_total_bytes'],'physical plus owned indexes exceed aggregate')
        self._poisoned=False;self._operation=None;self._scope=None;self._work=0;self._derived_charge=0
        self._derived=None;self._held=[];self._verified_g7=None
    def _ready(self):_need(not self._poisoned,'shared operation owner permanently poisoned')
    def _idle(self):
        self._ready();_need(self._operation is None,'one active provider operation only')
    def _begin(self,name,derived=0):
        self._idle();_need(type(derived)is int and 0<=derived<=256*2**20,'bounded derived whole reservation')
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
    def accounting(self):
        return {'physical_file_count':len(self._pins),'physical_bytes':self._physical_bytes,'index_reserved_bytes':self._index,
                'operation_work_reserved_bytes':self._work,'derived_whole_reserved_bytes':self._derived_charge,
                'charged_bytes':self._physical_bytes+self._index+self._work+self._derived_charge,
                'poisoned':self._poisoned,'active_operation':self._operation,'active_scope':None if self._scope is None else self._scope._tag,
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
            result={'schema':'promotion_v13_historical_map_coverage_v1','operation_tag':self._tag,'logical_map_sha256':self._spec['logical_map_canonical_sha256'],
                    'represented_count':len(self._represented),'complete_represented_coverage':True,'proof_acceptance':False,'full_port_complete':False}
            self._represented.clear();self._seen.clear();self._closed=True;self._owner._scope=None;return result
        except BaseException:
            self._owner._poison(self);raise

class _Provider:
    def __init__(self,owner,verify_archive):
        _need(type(owner)is _OperationBudget,'shared exact owner required');owner._idle();_need(owner._scope is None,'replacement provider cannot bypass live scope')
        self._owner=owner;self._policy=owner._policy;self._verify_archive=verify_archive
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
    def whole_file(self,operation_tag,path,sha256):
        try:
            self._owner._begin('whole_file:'+str(operation_tag))
            _need(type(operation_tag)is str and operation_tag in self._policy['whole_witness_operation_tags'],'closed historical whole operation tag')
            parts,whole=self._parts(path,sha256);parts=None
            result={'schema':'promotion_v13_historical_whole_digest_witness_v1','operation_tag':operation_tag,'logical_ref':{'path':path,'sha256':sha256},
                    'bytes':whole['bytes'],'ordered_parts_verified':True,'concatenated_whole_digest_verified':True,'current_filesystem_identity':False,
                    'usable_as_origin':False,'proof_acceptance':False,'full_port_complete':False}
            self._owner._finish();return result
        except BaseException:
            self._owner._poison();raise
    def _ensure_g7(self):
        if self._owner._verified_g7 is not None:return
        policy=self._policy['G7'];before_raw=self._owner._raw(policy['inventory_before']);after_raw=self._owner._raw(policy['inventory_after'])
        _need(before_raw==after_raw,'accepted inventory pair differs')
        inventory=_json(before_raw);_need(type(inventory)is dict,'closed inventory mapping')
        _need(_object_bytes(inventory)+4*2**20<=self._owner._work_limit,'inventory and verifier payload workspace exceed reserved work')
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
            self._owner._scope=scope;self._owner._finish();return scope
        except BaseException:
            self._owner._poison();raise
    def fixed_post_replay(self,capsule,physical_captured_refs,logical_captured_refs):
        captured=None;whole=None;post=None
        try:
            spec=self._policy['fixed_post_replay'];whole_spec=self._policy['whole_representations'][spec['whole_path']]['whole']
            self._owner._begin(spec['operation_tag'],whole_spec['bytes']);_need(self._owner._scope is None,'fixed replay cannot overlap digest scope')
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
            metadata=_metadata(result,self._policy['provider_budget']['max_metadata_result_bytes'])
            _need(metadata.get('proof_acceptance')is False and metadata.get('full_port_complete')is False,'post replay cannot grant proof acceptance')
            # Only the fixed validator ran. Its local aliases ended on normal
            # return; metadata contains no bytes. Remove our sole captured entry.
            _need(captured.pop(whole_spec['path'])is whole,'sole owned captured whole alias')
            captured=None;whole=None;result=None;post=None
            self._owner._derived=None;self._owner._finish();return metadata
        except BaseException:
            # The traceback may retain callback locals/captured aliases. Keep
            # the same owned buffer and reservation until the owner is discarded.
            self._owner._poison(captured,whole,post);raise

class HistoricalReader:
    """Narrow explicit historical file witness; raw/doc always remain physical."""
    def __init__(self,provider,operation_tag):
        _need(type(provider)is _Provider,'exact reviewed provider');provider._owner._ready()
        _need(operation_tag in provider._policy['whole_witness_operation_tags'],'closed historical reader scope')
        self._provider=provider;self._tag=operation_tag
    def raw(self,value):return self._provider._owner._raw(_ref(value))
    def doc(self,value):return _json(self.raw(value))
    def file(self,path,expected=None):
        owner=self._provider._owner;owner._ready();path=_path(str(path))
        if path in self._provider._policy['whole_representations']:
            _need(expected is not None,'logical whole requires explicit exact digest')
            self._provider.whole_file(self._tag,path,expected);return expected
        expected=expected or owner._pins.get(path);self.raw({'path':path,'sha256':expected});return expected
    def json(self,path,expected=None):
        owner=self._provider._owner;path=_path(str(path));expected=expected or owner._pins.get(path)
        return self.doc({'path':path,'sha256':expected})
    def bind(self,path,expected,retain=False):
        _need(type(retain)is bool,'primitive retain flag')
        if retain:return self.raw({'path':_path(str(path)),'sha256':expected})
        return self.file(path,expected)

def create_owner(physical_pins,physical_buffers):
    _need(type(physical_pins)is dict and type(physical_buffers)is dict,'explicit complete physical inputs')
    _need(physical_pins.get(POLICY_PATH)==POLICY_SHA,'fixed real policy pin required')
    raw=physical_buffers.get(POLICY_PATH);_need(type(raw)is bytes and _sha(raw)==POLICY_SHA,'fixed real policy bytes required')
    policy=_json(raw)
    _need(policy['schema']=='promotion_v13_closed_historical_representation_policy_v1'and policy['status']=='HELD_SOURCE_ONLY','closed source policy')
    _need(policy['G7']['verifier_source']['sha256']==VERIFIER_SHA and policy['fixed_post_replay']['source']['sha256']==POST_SHA,'fixed real verifier/post sources')
    return _OperationBudget(physical_pins,physical_buffers,policy)

def make_provider(owner,verifier_source_bytes):
    _need(type(owner)is _OperationBudget,'exact shared owner');owner._idle();_need(owner._scope is None,'shared live scope cannot be bypassed')
    value=owner._policy['G7']['verifier_source'];_need(value['sha256']==VERIFIER_SHA,'fixed real verifier binding')
    authenticated=owner._raw(value)
    _need(type(verifier_source_bytes)is bytes and verifier_source_bytes==authenticated and _sha(verifier_source_bytes)==VERIFIER_SHA,'fixed real verifier bytes')
    namespace={'__name__':'_fixed_pure_stream_verifier','__file__':value['path']}
    exec(compile(verifier_source_bytes,'<fixed-pure-stream-verifier>','exec',dont_inherit=True,optimize=0),namespace)
    return _Provider(owner,namespace['verify_archive'])
