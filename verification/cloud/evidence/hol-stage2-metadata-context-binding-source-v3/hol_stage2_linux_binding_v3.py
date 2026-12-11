"""Pure, non-activating origin/provider byte-bundle contract for G04.

All IO belongs to a future independently reviewed observer. This module takes
explicit bytes and external expected hashes, never paths to read or callbacks
that can assert a baseline, provider closure or theorem. Actual extraction and
outer collection do not exist in this source candidate; template anchors null.
"""
import hashlib
import json
import math
from pathlib import PurePosixPath
import re
import shlex
import struct
from datetime import datetime

from hol_stage2_linux_audit_v1 import validate_full_state, contract_from_bytes
from hol_stage2_linux_source_v1 import recipe as source_recipe, ocaml_string

ROOT_SHA='ff36862d820420ef2c448b325638b73f0e8d1809bb941b702ec783c7163f4f5b'
AUDITOR_SHA='4607bd38d607967f75e2d2ce08fd72ed43c871d1fe4620f36ca19e8b763d7467'
INVENTORY_SHA='2d702c62a256542c92e2f44ba98e1a659f4a8d7886579a234dd45f3a77f32b01'
PLAN_SHA='af1ace8227409969ffffe85b9dd3db4c156cdaf989937499ba21bc7e3bc240af'
TOOLCHAIN_SHA='057ea1d88db78266b2e75b0ff5e0e100036ab74c1a8c5995a1f677221863d7aa'
RUNNER_SHA='d6b55adeaba14a255d411e9fc37bad94a2850e5d0db41ea666de44f3a1c90de6'
BOOTSTRAP='Native_dynamic_restore_stage2_linux_baseline'
STANDARD_EPILOGUE='Std_exit'
ANCHORS=('binding_spec_sha256','actual_observations_sha256','provider_metadata_sha256','complete_member_hashes')
BASE_MEMBERS={'binding-spec.json','origin-root.json','origin-auditor.json','origin-ledger.json',
              'origin-result.json','actual-observations.json','provider-metadata.json',
              'origin-binding.json','provider-binding.json','exact-request.json','generation-clock.json',
              'observation-job/receipt.json','observation-job/request.json','observation-job/admission.json',
              'observation-job/samples.jsonl','observation-job/final-memory.json','observation-job/command.log'}
CONTROL_PINS={
 'Native_dynamic_restore_stage2_linux_baseline':'81e682431fc73da0a180f88b12c543e7aecd9b033fb3120ada2da68d642c8b3b',
 'Native_dynamic_restore_stage2_admission':'f566dc8bad8f2befb90a4ae1873efb3031913c9b2b791197eb8fd6fb53fa4eb4',
 'Native_dynamic_restore_stage2_server':'e13c89160afadd94802eeedd77a73c09a333587d8bc1d2cd3758dd82c2bf4f45'}


def require(value,message):
    if not value:raise ValueError(message)


def sha(value):
    require(type(value)is bytes,'raw bytes required')
    return hashlib.sha256(value).hexdigest()


def digest(value):
    require(type(value)is str and re.fullmatch('[0-9a-f]{64}',value),'invalid SHA256')
    return value


def canonical(value):return json.dumps(value,sort_keys=True,separators=(',',':'),ensure_ascii=True).encode()
def mapping_sha(value):return sha(canonical(value))


def strict_json(value):
    def pairs(items):
        result={}
        for key,item in items:
            require(key not in result,'duplicate JSON key');result[key]=item
        return result
    def nonfinite(value):raise ValueError('nonfinite JSON number')
    def finite(value):
        result=float(value);require(math.isfinite(result),'overflow JSON number');return result
    return json.loads(value,object_pairs_hook=pairs,parse_constant=nonfinite,parse_float=finite)


def fields(value,names):
    require(type(value)is dict and set(value)==set(names),'wrong closed record fields')
    return value


def same_json(left,right):
    if type(left)is not type(right):return False
    if isinstance(left,dict):return left.keys()==right.keys()and all(same_json(left[k],right[k])for k in left)
    if isinstance(left,list):return len(left)==len(right)and all(same_json(a,b)for a,b in zip(left,right))
    return left==right


def natural(value,positive=False):
    require(type(value)is int and value>=(1 if positive else 0),'invalid natural number')
    return value


def memory_headroom(raw,baseline=None):
    total=natural(raw['host_total_bytes'],True);available=natural(raw['host_available_bytes'])
    require(available<=total and raw['scope']=='visible cgroup v2 ancestors; host ancestors outside namespace are unobservable','wrong memory scope')
    groups=raw['cgroups'];require(type(groups)is list and groups,'missing cgroup ancestry')
    paths=[g['path']for g in groups]
    for path in paths:absolute(path)
    require(len(paths)==len(set(paths)),'duplicate cgroup ancestry')
    if baseline is not None:require(paths==[g['path']for g in baseline['cgroups']],'changed cgroup ancestry')
    headroom=available
    for i,group in enumerate(groups):
        usage=natural(group['usage_bytes']);fields(group['limits_bytes'],('memory.max','memory.high'))
        for limit in group['limits_bytes'].values():
            if limit is not None:headroom=min(headroom,max(0,natural(limit)-usage))
        for count in group['events'].values():natural(count)
        for key in ('oom','oom_kill'):
            natural(group['events'][key])
            if baseline is not None:require(group['events'][key]==baseline['cgroups'][i]['events'][key],'changed OOM counter')
    require(type(raw['effective_headroom_bytes'])is int and raw['effective_headroom_bytes']==headroom,'false effective headroom')
    return headroom


def check_policy(record,seconds):
    expected={'timeout_seconds':seconds,'rss_cap_bytes':2**30,'reserve_bytes':7*2**30,'sampling_seconds':0.1,
              'admission':'headroom >= RSS cap + reserve','live':'headroom >= reserve; summed process-group RSS <= cap',
              'warning':'sampling is not an allocation reservation or hard cgroup limit'}
    require(same_json(record['policy'],expected),'changed exact ordinary-job resource policy')


def process_identity(member):
    for key in ('pid','pgrp','start_ticks'):natural(member[key],True)
    for key in ('ppid','rss_bytes'):natural(member[key])
    require(type(member['state'])is str and len(member['state'])==1,'invalid process state')
    return member['pid'],member['start_ticks']


def absolute(value):
    require(type(value)is str and value.isascii(),'invalid path text')
    path=PurePosixPath(value)
    require(path.is_absolute()and str(path)==value and '..'not in path.parts and not any(ord(c)<32 or ord(c)==127 for c in value),'noncanonical absolute path')
    return path


def member_name(value):
    require(type(value)is str and value.isascii(),'invalid member text')
    path=PurePosixPath(value)
    require(not path.is_absolute()and str(path)==value and '..'not in path.parts and bool(path.parts)and all(re.fullmatch('[A-Za-z0-9_.-]+',p)for p in path.parts),'invalid logical member')
    return value


def anchor_template():
    return {'schema':'hol_stage2_binding_anchors_template_v1','expected_anchors':dict.fromkeys(ANCHORS),
            'actual_origin_binding':None,'actual_provider_binding':None,'readiness':False,
            'execution_authorized':False,'proof_acceptance':False,'full_port_complete':False}


def checked_bundle(bundle,anchors):
    fields(anchors,ANCHORS)
    require(type(bundle)is dict and type(anchors['complete_member_hashes'])is dict,'missing actual complete byte observations')
    pins=anchors['complete_member_hashes']
    require(set(bundle)==set(pins)and BASE_MEMBERS<=set(bundle),'missing/extra bundle member')
    for name,raw in bundle.items():member_name(name);require(sha(raw)==digest(pins[name]),'changed exact member bytes: '+name)
    for name,key in (('binding-spec.json','binding_spec_sha256'),('actual-observations.json','actual_observations_sha256'),('provider-metadata.json','provider_metadata_sha256')):
        require(pins[name]==digest(anchors[key]),'unbound actual observation anchor')
    require(pins['origin-root.json']==ROOT_SHA and pins['origin-auditor.json']==AUDITOR_SHA,'fake or substituted accepted342 origin')
    return pins


def ledger_state(ledger):
    fields(ledger,('exports','terms','state','new_definitions_observed','embedded_static32_ledger_sha256','prior_audit_lines_sha256','prior_audit_line_count'))
    fields(ledger['state'],('TYPE','CONSTANT'));fields(ledger['terms'],('AXIOM','DEFINITION','REWRITE'))
    rows={'TYPE':ledger['state']['TYPE'],'CONSTANT':ledger['state']['CONSTANT'],'TERM':[]}
    for kind in ('AXIOM','DEFINITION','REWRITE'):
        require(type(ledger['terms'][kind])is list,'wrong origin term list')
        for index,term in enumerate(ledger['terms'][kind]):
            fields(term,('free_variables','conclusion_encoding'))
            require(type(term['conclusion_encoding'])is str,'origin conclusion is not exact encoding')
            rows['TERM'].append([kind,str(index),'0',str(natural(term['free_variables'])),term['conclusion_encoding'].encode().hex()])
    validate_full_state(rows)
    require(type(ledger['exports'])is list and len(ledger['exports'])==516,'missing accepted516 export ledger')
    require(natural(ledger['new_definitions_observed'])==403,'changed accepted actual definition delta')
    return rows


def bind_origin(bundle,spec,artifacts,observation_sha):
    """Baseline terms come only from the fixed root→auditor→ledger hash chain."""
    require(sha(bundle['origin-root.json'])==ROOT_SHA and sha(bundle['origin-auditor.json'])==AUDITOR_SHA,'unaccepted origin root/auditor')
    root=strict_json(bundle['origin-root.json']);report=strict_json(bundle['origin-auditor.json'])
    require(root['component_replay_accepted']is True and root['accepted_mathematical_source_prefix']==342 and root['stage2_acceptance']is False and root['full_port_complete']is False,'wrong mathematical342 acceptance scope')
    require(root['auditor_report']['sha256']==AUDITOR_SHA and report['status']=='actual_remaining100_exact516_exports_and_strict_chain_verified','wrong accepted auditor report')
    require(report['full_port_complete']is False and report['historical_registry446_or_stage2_acceptance']is False,'overclaimed origin')
    require(sha(bundle['origin-result.json'])==digest(report['result_sha256'])and sha(bundle['origin-ledger.json'])==digest(report['ledger_sha256']),'origin result/ledger hash differs from accepted auditor')
    result=strict_json(bundle['origin-result.json']);ledger=strict_json(bundle['origin-ledger.json'])
    require(result['status']=='fresh_remaining100_exact516_exports_and_state_extension_passed'and result['ledger_sha256']==report['ledger_sha256'],'wrong accepted origin result')
    require(result['full_port_complete']is False and result['port_proof_acceptance']is False,'overclaimed original result')
    rows=ledger_state(ledger)
    counts={k:sum(row[0]==k for row in rows['TERM'])for k in ('AXIOM','DEFINITION','REWRITE')}
    require(counts==root['state_counts']==report['state_counts'],'accepted origin state counts differ')
    require({k:len(rows[k])for k in ('TYPE','CONSTANT')}==root['registry_counts']==report['registry_counts'],'accepted origin registry counts differ')
    commands=result['commands'];require(type(commands)is list and len(commands)==106,'wrong accepted106 receipt sequence')
    links=[r for r in commands if r['label']=='link'];require(len(links)==1,'missing accepted link')
    argv=links[0]['command'];start=argv.index('zarith.cma')+1
    old_objects=argv[start:-2]
    require(argv[start-2:start]==['unix.cma','zarith.cma']and argv[-2]=='-o'and old_objects and len(old_objects)==len(set(old_objects)),'wrong accepted complete prior object order')
    current={}
    for original in old_objects:
        require(absolute(original).suffix=='.cmo'and original in result['inputs'],'unbound original link object')
        matches=[(name,row)for name,row in artifacts.items()if row['origin']=='accepted342'and row['original_path']==original]
        require(len(matches)==1,'missing/duplicate current origin object')
        name,row=matches[0];require(row['sha256']==result['inputs'][original],'origin object bytes changed')
        current[original]={'member':name,'path':row['path'],'sha256':row['sha256']}
    for name,row in artifacts.items():
        if row['origin']=='accepted342':
            require(row['original_path']in result['inputs']and result['inputs'][row['original_path']]==row['sha256'],'forged accepted interface/object origin')
    value={'schema':'hol_stage2_current_origin_binding_v1','root_sha256':ROOT_SHA,'auditor_sha256':AUDITOR_SHA,
           'result_sha256':report['result_sha256'],'ledger_sha256':report['ledger_sha256'],
           'baseline_state_sha256':mapping_sha(rows),'original_link_object_order':old_objects,
           'current_link_objects':current,'actual_observations_sha256':observation_sha,
           'historical_registry446_or_warm_stage1_identity_claimed':False,'proof_acceptance':False,'full_port_complete':False}
    require(same_json(strict_json(bundle['origin-binding.json']),value),'origin binding was not derived from accepted bytes')
    return rows,result,value


def resolve_observed_path(path,paths,visited=None):
    """Derive canonical names from captured lstat/readlink, never a claimed result."""
    pending=list(absolute(path).parts[1:]);resolved=[];hops=0
    while pending:
        part=pending.pop(0)
        if part in ('','.'):continue
        if part=='..':
            require(resolved,'symlink escapes filesystem root');resolved.pop();continue
        candidate='/'+ '/'.join(resolved+[part])
        require(candidate in paths,'missing intermediate alias resolution identity')
        if visited is not None:visited.add(candidate)
        row=paths[candidate]
        if row['kind']=='symlink':
            hops+=1;require(hops<=40,'symlink cycle or excessive alias chain')
            target=row['link_target']
            require(type(target)is str and target and target.isascii()and not any(ord(c)<32 or ord(c)==127 for c in target),'invalid observed symlink text')
            if target.startswith('/'):resolved=[]
            pending=target.split('/')+pending
        else:
            require(not pending or row['kind']=='directory','nondirectory intermediate path')
            resolved.append(part)
    result='/'+ '/'.join(resolved)
    require(result in paths and paths[result]['kind']!='symlink','missing canonical path identity')
    if visited is not None:visited.add(result);visited.add('/')
    return result


def runtime_artifact_identities(inputs,artifacts,snapshot,bundle):
    """Join provider observation identities to the later full Snapshot capture."""
    selected={row['path']:member for member,row in artifacts.items()if row['path']in inputs}
    required=set()
    for path,member in selected.items():
        require(inputs[path]==sha(bundle[member]),'runtime artifact input bytes differ')
        resolve_observed_path(path,snapshot['paths'],required)
        target=snapshot['paths'][path]['canonical_path']
        require(snapshot['paths'][target]['size']==len(bundle[member]),'canonical artifact size differs from supplied bytes')
        for parent in (*absolute(path).parents,*absolute(target).parents):required.add(str(parent))
        required.add(path);required.add(target)
    result={}
    for path in sorted(required):
        row=snapshot['paths'][path]
        times=None if row['kind']=='directory'else[row['size'],row['mtime_ns'],row['ctime_ns']]
        result[path]=[[row['dev'],row['ino'],row['mode']&0o170000,row['link_target'],times],row['canonical_path']]
    return result


def validate_observations(document,artifacts):
    """Require complete before/after content, identity, alias and membership maps.

    These are explicit raw observations from a separately authenticated future
    observer; equality is finite evidence, not atomic write-and-restore safety.
    """
    fields(document,('schema','before','after','observer_receipt_member','scope'))
    require(document['schema']=='hol_stage2_complete_artifact_observations_v1','wrong observation schema')
    require(document['scope']=='finite_before_after_content_identity_alias_membership','wrong observation scope')
    require(same_json(document['before'],document['after']),'artifact bytes/identity/alias/membership changed')
    snapshot=fields(document['before'],('files','paths','trees'))
    require(type(snapshot['files'])is dict and type(snapshot['paths'])is dict and type(snapshot['trees'])is dict,'invalid observation maps')
    expected={row['path']:row['sha256']for row in artifacts.values()}
    require(len(expected)==len(artifacts)and snapshot['files']==expected,'incomplete/extra current artifact observation')
    for path,row in snapshot['paths'].items():
        absolute(path);fields(row,('canonical_path','kind','dev','ino','mode','nlink','size','mtime_ns','ctime_ns','link_target'))
        absolute(row['canonical_path']);require(row['kind']in ('regular','symlink','directory'),'special observed path')
        for key in ('dev','ino','mode','nlink'):natural(row[key],key=='nlink')
        require(row['mode']&0o170000=={'regular':0o100000,'directory':0o040000,'symlink':0o120000}[row['kind']],'stat mode/kind mismatch')
        if row['kind']=='directory':
            require(all(row[k]is None for k in ('size','mtime_ns','ctime_ns','link_target')),'directory observation uses mutable metadata')
        else:
            for key in ('size','mtime_ns','ctime_ns'):natural(row[key])
            require(row['nlink']==1,'hardlinked observed file')
            require(row['kind']=='symlink'or row['link_target']is None,'regular file carries symlink text')
    for path,row in snapshot['paths'].items():
        target=resolve_observed_path(path,snapshot['paths'])
        require(row['canonical_path']==target,'claimed canonical path differs from captured aliases')
        if row['kind']!='symlink':
            require(same_json(row,snapshot['paths'][target]),'regular/directory identity differs across ancestor alias')
    for path,pin in snapshot['files'].items():
        lexical=absolute(path);digest(pin);require(path in snapshot['paths'],'missing leaf identity')
        leaf=fields(snapshot['paths'][path],('canonical_path','kind','dev','ino','mode','nlink','size','mtime_ns','ctime_ns','link_target'))
        target=absolute(leaf['canonical_path'])
        require(leaf['kind']in ('regular','symlink')and leaf['nlink']==1,'special or hardlinked artifact')
        for key in ('dev','ino','size','mtime_ns','ctime_ns'):natural(leaf[key])
        require(all(str(p)in snapshot['paths']for p in (*lexical.parents,*target.parents,target)),'unobserved alias/ancestor path')
        canonical_row=snapshot['paths'][str(target)]
        require(canonical_row['kind']=='regular'and canonical_row['canonical_path']==str(target),'unobserved canonical regular file')
        if leaf['kind']=='regular':require(leaf['link_target']is None,'regular leaf carries alias')
        else:require(type(leaf['link_target'])is str and leaf['link_target'],'missing symlink text')
    for root,members in snapshot['trees'].items():
        absolute(root);require(root in snapshot['paths']and snapshot['paths'][root]['kind']=='directory'and type(members)is dict,'invalid complete membership root')
        for relative,entry in members.items():
            member_name(relative);fields(entry,('kind','canonical_path'))
            path=str(PurePosixPath(root)/relative)
            require(path in snapshot['paths']and entry['kind']==snapshot['paths'][path]['kind']and entry['canonical_path']==snapshot['paths'][path]['canonical_path'],'membership identity mismatch')
        observed_descendants={str(PurePosixPath(path).relative_to(PurePosixPath(root)))for path in snapshot['paths']if path!=root and PurePosixPath(path).is_relative_to(PurePosixPath(root))}
        require(set(members)==observed_descendants,'complete membership omits an observed descendant')
    require(snapshot['trees'],'missing complete directory memberships')
    for path in expected:
        containing=[root for root in snapshot['trees']if PurePosixPath(path).is_relative_to(PurePosixPath(root))]
        require(containing,'artifact outside all complete membership roots')
        for root in containing:
            relative=str(PurePosixPath(path).relative_to(PurePosixPath(root)))
            require(relative in snapshot['trees'][root],'artifact omitted from enclosing membership')
    return snapshot


def elf_dependencies(raw):
    """Bounded pure ELF64 little-endian x86-64 dynamic-origin decoder."""
    require(type(raw)is bytes and len(raw)>=64 and raw[:7]==b'\x7fELF\x02\x01\x01','not selected Linux x86-64 ELF')
    e_type,e_machine,e_version=struct.unpack_from('<HHI',raw,16)
    require(e_type in (2,3)and e_machine==62 and e_version==1,'wrong native ELF architecture/type')
    phoff=struct.unpack_from('<Q',raw,32)[0];ehsize,phentsize,phnum=struct.unpack_from('<HHH',raw,52)
    require(ehsize==64 and phentsize==56 and 0<phnum<=4096 and phoff+56*phnum<=len(raw),'invalid ELF program headers')
    headers=[]
    for i in range(phnum):
        row=struct.unpack_from('<IIQQQQQQ',raw,phoff+i*56)
        kind,flags,offset,vaddr,paddr,filesz,memsz,align=row
        require(offset+filesz<=len(raw)and filesz<=memsz,'ELF segment outside bytes')
        headers.append(row)
    loads=[h for h in headers if h[0]==1]
    def cstring(start,limit):
        require(0<=start<limit<=len(raw),'ELF string bounds')
        end=raw.find(b'\0',start,limit);require(end>=start,'unterminated ELF string')
        value=raw[start:end].decode('ascii');require(value and not any(ord(c)<32 or ord(c)==127 for c in value),'invalid ELF dependency name')
        return value
    interp=[h for h in headers if h[0]==3];require(len(interp)<=1,'duplicate interpreter segment')
    interpreter=cstring(interp[0][2],interp[0][2]+interp[0][5])if interp else None
    if interpreter is not None:absolute(interpreter)
    dynamic=[h for h in headers if h[0]==2];require(len(dynamic)<=1,'duplicate dynamic segment')
    if not dynamic:return {'interpreter':interpreter,'needed':[],'soname':None,'rpath':None,'runpath':None}
    segment=dynamic[0];require(segment[5]%16==0,'unaligned dynamic table')
    entries=[];ended=False
    for pos in range(segment[2],segment[2]+segment[5],16):
        tag,value=struct.unpack_from('<qQ',raw,pos)
        if ended:require(tag==value==0,'nonzero dynamic trailing data');continue
        if tag==0:ended=True
        else:entries.append((tag,value))
    require(ended,'unterminated dynamic table')
    values={tag:[v for t,v in entries if t==tag]for tag in (5,10,14,15,29)}
    require(len(values[5])==len(values[10])==1 and all(len(values[k])<=1 for k in (14,15,29)),'ambiguous ELF string table/loader path')
    address=values[5][0];size=values[10][0]
    matches=[h for h in loads if h[3]<=address and address+size<=h[3]+h[5]]
    require(len(matches)==1 and size>0,'unmapped/ambiguous ELF dynamic strings')
    start=matches[0][2]+address-matches[0][3]
    def string(index):require(index<size,'ELF dynamic string index');return cstring(start+index,start+size)
    needed=[string(v)for tag,v in entries if tag==1]
    require(len(needed)==len(set(needed)),'duplicate DT_NEEDED')
    return {'interpreter':interpreter,'needed':needed,
            **{name:string(values[tag][0])if values[tag]else None for tag,name in ((14,'soname'),(15,'rpath'),(29,'runpath'))}}


def render_late_controls(templates,run_directory,nonce,object_paths,load_units):
    require(set(templates)==set(CONTROL_PINS),'wrong controls-v4 set')
    absolute(run_directory);digest(nonce)
    require(type(object_paths)is list and len(object_paths)==len(set(object_paths))==35,'wrong fixed object paths')
    for path,unit in zip(object_paths,load_units):require(absolute(path).name==unit.lower()+'.cmo','wrong fixed unit path/order')
    configuration='\n'.join(['let directory = '+ocaml_string(run_directory),'let nonce = '+ocaml_string(nonce),
                              'let object_paths = ['+';'.join(ocaml_string(p)for p in object_paths)+']'])
    rendered={}
    for unit,raw in templates.items():
        require(sha(raw)==CONTROL_PINS[unit]and raw.count(b'@@CONFIG@@')==1,'changed late-digest control template')
        rendered[unit]=raw.replace(b'@@CONFIG@@',configuration.encode())
    return rendered


def canonical_runner_inputs(growing,paths):
    """Project complete authenticated lexical inputs to linux_job's exact map.

    No alias evidence is removed from the artifact bundle or observation. Each
    canonical target must itself be an explicit input with the same bytes.
    Unknown, nonregular, inconsistent or unbound resolutions refuse.
    """
    require(type(growing)is dict and type(paths)is dict,'missing complete input/path map')
    canonical={}
    for path,pin in growing.items():
        absolute(path);digest(pin)
        require(path in paths and paths[path]['kind']in('regular','symlink'),'unobserved or non-file lexical input')
        target=paths[path]['canonical_path'];absolute(target)
        require(target in paths and paths[target]['canonical_path']==target and paths[target]['kind']=='regular','invalid canonical input target')
        require(growing.get(target)==pin,'canonical target absent or byte-inconsistent in complete input closure')
        require(target not in canonical or canonical[target]==pin,'conflicting aliases for one canonical input')
        canonical[target]=pin
    return canonical


def pure_job_receipt(bundle,members,expected,growing,paths):
    """Strict byte-bound ordinary linux_job receipt; no OS/path operations."""
    fields(members,('receipt','request','admission','samples','final_memory','log'))
    fields(expected,('command','cwd','outputs','seconds','executable'))
    require(type(expected['command'])is list and expected['command']and all(type(arg)is str for arg in expected['command']),'invalid exact argv')
    absolute(expected['cwd']);absolute(expected['command'][0]);natural(expected['seconds'],True)
    fields(expected['executable'],('path','sha256'));absolute(expected['executable']['path']);digest(expected['executable']['sha256'])
    require(type(growing)is dict,'invalid growing input map')
    for path,pin in growing.items():absolute(path);digest(pin)
    require(growing.get(expected['command'][0])==expected['executable']['sha256']and growing.get(expected['executable']['path'])==expected['executable']['sha256'],'command executable outside exact authenticated input closure')
    require(expected['command'][0]in paths and paths[expected['command'][0]]['canonical_path']==expected['executable']['path'],'command executable alias differs from authenticated path map')
    require(type(expected['outputs'])is list and len(expected['outputs'])==len(set(expected['outputs'])),'duplicate expected outputs')
    values={k:bundle[member_name(v)]for k,v in members.items()}
    receipt=strict_json(values['receipt']);request=strict_json(values['request'])
    common={'schema','started_utc','command','cwd','runner_sha256','full_port_complete','proof_acceptance','scope','policy','status','exit_code','failure','executable','inputs','expected_outputs'}
    fields(request,common)
    fields(receipt,common|{'outputs','leader','elapsed_seconds','minimum_headroom_bytes','sampled_peak_group_rss_bytes','children_peak_rss_kib','children_peak_scope','finished_utc','evidence_files'})
    require(request['status']=='not_started'and request['exit_code']is None and request['failure']is None,'invalid immutable job request')
    require(receipt['status']=='command_passed_not_proof_accepted'and type(receipt['exit_code'])is int and receipt['exit_code']==0 and receipt['failure']is None,'metadata/compile job did not pass')
    for row in (request,receipt):
        require(type(row['schema'])is int and row['schema']==1 and row['runner_sha256']==RUNNER_SHA,'wrong fixed command runner')
        require(row['full_port_complete']is False and row['proof_acceptance']is False and row['scope']=='command execution evidence only','wrong command evidence scope')
        check_policy(row,expected['seconds'])
    for key in common-{'status','exit_code','failure'}:require(same_json(request[key],receipt[key]),'request/receipt field drift')
    require(same_json(receipt['command'],expected['command'])and receipt['cwd']==expected['cwd'],'unreviewed exact command/cwd')
    require(same_json(receipt['inputs'],canonical_runner_inputs(growing,paths)),'incomplete exact canonical command input chain')
    require(receipt['expected_outputs']==expected['outputs']and set(receipt['outputs'])==set(expected['outputs'])and not set(receipt['outputs'])&set(growing),'wrong fresh output partition')
    for path,pin in receipt['outputs'].items():absolute(path);digest(pin)
    require(same_json(receipt['executable'],expected['executable']),'unbound command executable identity')
    labels={'request.json':'request','admission.json':'admission','samples.jsonl':'samples','final-memory.json':'final_memory','command.log':'log'}
    require(receipt['evidence_files']=={name:sha(values[key])for name,key in labels.items()},'missing/extra/mutated command evidence')
    admission=strict_json(values['admission']);final=strict_json(values['final_memory'])
    minimum=memory_headroom(admission);require(minimum>=8*2**30,'ordinary command lacked cap+reserve admission')
    leader=receipt['leader'];identity=process_identity(leader);require(leader['pid']==leader['pgrp'],'invalid ordinary command group')
    samples=values['samples'];require(samples.endswith(b'\n')and b'\r'not in samples,'invalid sample stream framing')
    previous=peak=count=0
    for line in samples[:-1].split(b'\n'):
        sample=strict_json(line);fields(sample,('memory','members','elapsed_seconds'))
        now=sample['elapsed_seconds'];require(type(now)in(int,float)and math.isfinite(now)and previous<=now<=expected['seconds'],'ordinary sample outside command deadline')
        previous=now;minimum=min(minimum,memory_headroom(sample['memory'],admission))
        require(type(sample['members'])is list,'invalid ordinary sampled members')
        ids=[process_identity(p)for p in sample['members']]
        require(len(ids)==len({pid for pid,start in ids}),'duplicate sampled ordinary process')
        for p,item in zip(sample['members'],ids):require(p['pgrp']==leader['pid']and(p['pid']!=leader['pid']or item==identity),'ordinary command escaped group/reused leader')
        rss=sum(p['rss_bytes']for p in sample['members']);require(rss<=2**30 and minimum>=7*2**30,'ordinary command resource violation')
        peak=max(peak,rss);count+=1
    require(count>0 and natural(receipt['sampled_peak_group_rss_bytes'])==peak and natural(receipt['minimum_headroom_bytes'])==minimum,'wrong ordinary resource summaries')
    require(type(receipt['elapsed_seconds'])in(int,float)and math.isfinite(receipt['elapsed_seconds'])and previous<=receipt['elapsed_seconds']<=expected['seconds'],'invalid ordinary elapsed time/deadline')
    require(memory_headroom(final,admission)>=7*2**30,'final ordinary observation violates reserve')
    natural(receipt['children_peak_rss_kib'])
    require(receipt['children_peak_scope']=='Linux cumulative child rusage for this runner process','changed child rusage scope')
    timestamps=[]
    for key in ('started_utc','finished_utc'):
        value=receipt[key]
        require(type(value)is str and re.fullmatch(r'\d{4}-\d{2}-\d{2}T\d{2}:\d{2}:\d{2}(?:\.\d{6})?\+00:00',value),'noncanonical UTC receipt timestamp')
        timestamps.append(datetime.fromisoformat(value))
    require(timestamps[0]<=timestamps[1],'ordinary receipt UTC chronology reversed')
    return receipt


def provider_relation(metadata,artifacts,baseline_order,load_units,baseline_project_units):
    fields(metadata,('schema','units','baseline_registry','baseline_initializer_order','primitive_exports','metadata_source_review_sha256','code_containers','linkage'))
    require(metadata['schema']=='hol_stage2_complete_ocaml_provider_metadata_v1','wrong metadata schema')
    require(type(metadata['units'])is list and metadata['units'],'missing complete provider descriptors')
    units={};interfaces={}
    for row in metadata['units']:
        fields(row,('unit','cmi_member','code_member','self_crc','interface_imports','required_initializers','global_reads','provided_globals','primitives','origin'))
        name=row['unit'];require(type(name)is str and re.fullmatch('[A-Z][A-Za-z0-9_]*',name)and name not in units,'duplicate/shadowed provider unit')
        require(row['origin']in('accepted342','toolchain','fresh36'),'unknown provider origin')
        cmi=row['cmi_member'];require(cmi in artifacts and artifacts[cmi]['kind']=='cmi'and artifacts[cmi]['origin']==row['origin'],'unbound interface origin')
        require(cmi not in interfaces,'same interface supplied for multiple units');interfaces[cmi]=name
        require(type(row['self_crc'])is str and re.fullmatch('[0-9a-f]{32}',row['self_crc']),'absent or malformed self CRC')
        require(type(row['interface_imports'])is dict,'wrong complete interface imports')
        require(row['interface_imports'].get(name)==row['self_crc'],'self CMI/CMO import CRC mismatch')
        for key in ('required_initializers','global_reads','provided_globals','primitives'):
            require(type(row[key])is list and all(type(v)is str for v in row[key])and len(row[key])==len(set(row[key])),'malformed/duplicate metadata relation')
        code=row['code_member']
        if code is None:require(not any(row[k]for k in ('required_initializers','global_reads','provided_globals','primitives')),'signature-only provider initializes code')
        else:
            require(code in artifacts and artifacts[code]['kind']in('cmo','cma')and artifacts[code]['origin']==row['origin'],'unbound object/archive origin')
            require(row['provided_globals']==[name],'unexpected provided compilation units')
        units[name]=row
    for row in units.values():
        for name,crc in row['interface_imports'].items():require(name in units and crc==units[name]['self_crc'],'unresolved/ambiguous import CRC')
    require(set(interfaces)=={name for name,row in artifacts.items()if row['kind']=='cmi'},'uninspected interface in admitted search/input closure')
    containers=metadata['code_containers'];require(type(containers)is dict,'missing complete object/archive descriptors')
    require(set(containers)=={name for name,row in artifacts.items()if row['kind']in('cmo','cma')},'orphan/uninspected code artifact')
    for member,names in containers.items():
        require(type(names)is list and names and len(names)==len(set(names)),'invalid archive/object member order')
        require(all(name in units and units[name]['code_member']==member for name in names),'code container descriptor mismatch')
        require(set(names)=={name for name,row in units.items()if row['code_member']==member},'incomplete object/archive unit coverage')
        if artifacts[member]['kind']=='cmo':require(len(names)==1,'ordinary object defines extra units')
    require(type(baseline_order)is list and len(baseline_order)==len(set(baseline_order))and baseline_order[-2:]==[BOOTSTRAP,STANDARD_EPILOGUE],'wrong complete normal-link initializer order')
    require(metadata['baseline_initializer_order']==baseline_order and metadata['baseline_registry']==sorted(baseline_order),'registry not derived from complete baseline initializer metadata')
    require('Dynlink'in baseline_order and not set(baseline_order)&set(load_units),'missing Dynlink or repeated dynamic initialization')
    require([n for n in baseline_order if n in set(baseline_project_units)]==baseline_project_units,'baseline does not initialize exactly accepted mathematical342 in order')
    # Preserve the complete linked order, including the standard epilogue.
    # Baseline registry membership is not initialization completion: the host
    # pauses inside BOOTSTRAP before its SETGLOBAL and before Std_exit runs.
    available=set()
    for name in baseline_order:
        require(name in units and units[name]['code_member']is not None,'unavailable authorized initializer')
        row=units[name]
        require(set(row['required_initializers'])<=available and set(row['global_reads'])<=available,'unresolved/out-of-order initialized global')
        available.add(name)
    require(units[STANDARD_EPILOGUE]['origin']=='toolchain','standard epilogue has a non-toolchain origin')
    available.difference_update((BOOTSTRAP,STANDARD_EPILOGUE))
    for name in load_units:
        require(name in units and units[name]['code_member']is not None,'unavailable authorized dynamic initializer')
        row=units[name]
        require(set(row['required_initializers'])<=available and set(row['global_reads'])<=available,'dynamic unit reads an uninitialized or out-of-order global')
        available.add(name)
    require({n for n,r in units.items()if r['origin']=='fresh36'}=={BOOTSTRAP,*load_units},'extra/missing fresh36 unit provider')
    return units


def native_relation(bundle,artifacts,resolutions,primitive_providers,metadata):
    native={name:elf_dependencies(bundle[name])for name,row in artifacts.items()if row['kind']=='elf'}
    require(set(resolutions)==set(native),'missing/extra native origin descriptor')
    for name,facts in native.items():
        row=fields(resolutions[name],('needed','interpreter'))
        require(type(row['needed'])is dict and set(row['needed'])==set(facts['needed']),'incomplete native DT_NEEDED closure')
        for soname,member in row['needed'].items():
            require(member in native and native[member]['soname']==soname,'native dependency bound to wrong SONAME/bytes')
        if facts['interpreter']is None:require(row['interpreter']is None,'invented native interpreter')
        else:require(row['interpreter']in native and artifacts[row['interpreter']]['path']==facts['interpreter'],'unbound exact ELF interpreter origin')
    active=set(metadata['baseline_initializer_order'])|{r['unit']for r in metadata['units']if r['origin']=='fresh36'}
    required={p for row in metadata['units']if row['unit']in active for p in row['primitives']}
    require(type(primitive_providers)is dict and set(primitive_providers)==required,'missing/extra OCaml primitive provider')
    exports=metadata['primitive_exports'];require(type(exports)is dict,'missing actual primitive export observations')
    for primitive,member in primitive_providers.items():
        require(member in native and type(exports.get(member))is list and primitive in exports[member],'primitive not exported by exact authenticated native provider')
    require(set(exports)<=set(native)and all(len(v)==len(set(v))and all(type(n)is str for n in v)for v in exports.values()),'ambiguous primitive export observations')
    return native


def bind_linkage(metadata,artifacts,link_command,baseline_path,baseline_order,search_directories,search_members,stdlib):
    """Bind descriptor order to explicit link argv and measured implicit inputs."""
    linkage=fields(metadata['linkage'],('bytecode_member','explicit_arguments','implicit_standard_inputs','segments'))
    output=linkage['bytecode_member']
    require(output in artifacts and artifacts[output]['kind']=='bytecode'and artifacts[output]['path']==baseline_path,'wrong symbol-table bytecode origin')
    start=link_command.index('unix.cma');arguments=link_command[start:-2]
    require(linkage['explicit_arguments']==arguments,'metadata not bound to exact baseline link argv')
    explicit=[]
    for argument in arguments:
        if '/'in argument:chosen=argument
        else:
            candidates=[str(PurePosixPath(directory)/argument)for directory in search_directories if argument in search_members[directory]]
            require(candidates,'unresolved actual linker search argument');chosen=candidates[0]
        matches=[name for name,row in artifacts.items()if row['kind']in('cmo','cma')and row['path']==chosen]
        require(len(matches)==1,'ambiguous/missing exact linker library/object');explicit.append(matches[0])
    implicit=linkage['implicit_standard_inputs'];require(type(implicit)is list and len(implicit)==len(set(implicit))==2,'exact normal-link standard inputs required')
    require(set(implicit).isdisjoint(explicit),'explicit link input duplicated as implicit')
    expected_standard=((str(PurePosixPath(stdlib)/'stdlib.cma'),'cma'),(str(PurePosixPath(stdlib)/'std_exit.cmo'),'cmo'))
    for member,(path,kind) in zip(implicit,expected_standard):
        require(member in artifacts and artifacts[member]['origin']=='toolchain'and artifacts[member]['path']==path and artifacts[member]['kind']==kind,'wrong exact ordered standard-link provider')
    require(metadata['code_containers'][implicit[1]]==[STANDARD_EPILOGUE],'standard epilogue object has unexpected units')
    require(explicit and artifacts[explicit[-1]]['kind']=='cmo'and artifacts[explicit[-1]]['origin']=='fresh36'and metadata['code_containers'][explicit[-1]]==[BOOTSTRAP],'bootstrap is not the exact final explicit object')
    require(not any(flag in link_command for flag in ('-nopervasives','-nostdlib','-output-obj','-output-complete-obj','-custom','-make-runtime')),'changed normal-link semantics')
    segments=linkage['segments'];require(type(segments)is list and segments,'missing complete bytecode initializer segments')
    flattened=[];seen=[]
    for row in segments:
        fields(row,('code_member','units'))
        member=row['code_member'];require(member in explicit+implicit and member not in seen,'unlinked/repeated code initializer segment');seen.append(member)
        full=metadata['code_containers'][member];selected=row['units']
        require(type(selected)is list and len(selected)==len(set(selected))and [n for n in full if n in set(selected)]==selected,'archive unit ordering/subset changed')
        if artifacts[member]['kind']=='cmo':require(selected==full,'ordinary linked object initializer omitted')
        flattened+=selected
    require(seen==[implicit[0],*explicit,implicit[1]],'complete normal-link standard/explicit/epilogue segment order differs')
    require(flattened==baseline_order,'registry initializer order is not actual linked code order')


def runtime_native_candidates(native,resolutions,artifacts,snapshot,runtime_member,primitive_providers):
    """Exact candidates, NOT proof of loader selection; runtime maps are required."""
    required={runtime_member,*primitive_providers.values()};pending=list(required)
    while pending:
        member=pending.pop();require(member in native,'runtime native root absent')
        next_members=list(resolutions[member]['needed'].values())
        if resolutions[member]['interpreter']is not None:next_members.append(resolutions[member]['interpreter'])
        for target in next_members:
            if target not in required:required.add(target);pending.append(target)
    sonames=[native[m]['soname']for m in required if native[m]['soname']is not None]
    require(len(sonames)==len(set(sonames)),'ambiguous reachable native SONAME/interposition candidate')
    result={}
    for member in sorted(required):
        source=artifacts[member];observed=snapshot['paths'][source['path']]
        canonical_path=observed['canonical_path'];physical=snapshot['paths'][canonical_path]
        require(physical['kind']=='regular'and physical['nlink']==1 and canonical_path not in result,'ambiguous native canonical identity')
        result[canonical_path]={'sha256':source['sha256'],**{k:physical[k]for k in('dev','ino','mode','nlink','size','mtime_ns','ctime_ns')},
                                'elf_needed':native[member]['needed'],'soname':native[member]['soname'],
                                'root_kind':'runtime'if member==runtime_member else'primitive'if member in primitive_providers.values()else'dependency'}
    return result


def bind_staged_source_path(path,build,unit):
    require(path==str(absolute(build)/(unit.lower()+'.ml')),'staged unit source is not exact compiler cwd input')


def accepted_parser_origin(result):
    origins=set()
    for command in result['commands']:
        argv=command['command']
        if '-pp'in argv:
            require(argv.count('-pp')==1,'ambiguous accepted preprocessor argument')
            pp=shlex.split(argv[argv.index('-pp')+1])
            require(pp[-3:-2]==['-I']and pp[-1:] == ['pa_j.cmo'],'accepted parser origin is not explicit exact core load')
            origins.add(str(absolute(pp[-2])/'pa_j.cmo'))
    require(len(origins)==1,'missing/ambiguous accepted actual parser origin')
    path=origins.pop();require(path in result['inputs'],'accepted parser object absent from actual input chain')
    digest(result['inputs'][path]);return path


def bind_preprocessor_inputs(parameters,artifacts,trees,original_parser):
    """Direct camlp5 loads must resolve to actually bound code, not just names."""
    directories=[parameters['build'],parameters['package_dirs']['camlp5'],parameters['core']]
    require(all(directory in trees for directory in directories),'missing preprocessor search membership')
    selected={}
    for name in ('pa_lexer.cmo','pa_extend.cmo','q_MLast.cmo','pa_j.cmo'):
        matches=[str(PurePosixPath(directory)/name)for directory in directories if name in trees[directory]]
        require(len(matches)==1,'unresolved or shadowed preprocessor object in declared search scope')
        candidates=[member for member,row in artifacts.items()if row['path']==matches[0]and row['kind']=='cmo'and row['origin']in('toolchain','accepted342')]
        require(len(candidates)==1,'unbound or shadowed preprocessor object origin')
        selected[name]=candidates[0]
    parser=artifacts[selected['pa_j.cmo']]
    require(parser['path']==str(PurePosixPath(parameters['core'])/'pa_j.cmo')and parser['origin']=='accepted342'and parser['original_path']==original_parser,'HOL syntax parser is not exact accepted original/current core object')
    return selected


def bind_preprocessor_units(selected,metadata):
    expected={'pa_lexer.cmo':'Pa_lexer','pa_extend.cmo':'Pa_extend','q_MLast.cmo':'Q_MLast','pa_j.cmo':'Pa_j'}
    require(set(selected)==set(expected),'wrong fixed parser object set')
    for name,unit in expected.items():
        require(metadata['code_containers'].get(selected[name])==[unit],'preprocessor filename selects wrong actual compilation unit')


def validate_generation_clock(clock,receipt_bytes,review_sha,producer_sha):
    fields(clock,('schema','clock','generation_started_monotonic','boot_id','producer_identity','source_review_sha256','jobs'))
    require(clock['schema']=='hol_stage2_complete_generation_clock_v1'and clock['clock']=='CLOCK_MONOTONIC','wrong generation clock domain')
    origin=clock['generation_started_monotonic']
    require(type(origin)in(int,float)and math.isfinite(origin)and origin>=0,'invalid generation clock origin')
    require(type(clock['boot_id'])is str and re.fullmatch('[0-9a-f]{8}(?:-[0-9a-f]{4}){3}-[0-9a-f]{12}',clock['boot_id']),'invalid observed boot identity')
    require(clock['source_review_sha256']==digest(review_sha),'unbound generation clock observer source review')
    identity=fields(clock['producer_identity'],('pid','start_ticks','executable_sha256'))
    natural(identity['pid'],True);natural(identity['start_ticks'],True)
    require(identity['executable_sha256']==digest(producer_sha),'generation clock producer executable changed')
    require(type(clock['jobs'])is list and len(clock['jobs'])==len(receipt_bytes)==39,'missing complete37+metadata+observer clock records')
    prior=origin
    for row,raw in zip(clock['jobs'],receipt_bytes):
        fields(row,('receipt_sha256','started_monotonic','finished_monotonic'))
        begin=row['started_monotonic'];end=row['finished_monotonic']
        require(all(type(v)in(int,float)and math.isfinite(v)for v in(begin,end))and prior<=begin<=end and end-origin<=7200,'generation chronology/gap/budget violation')
        elapsed=strict_json(raw)['elapsed_seconds']
        require(type(elapsed)in(int,float)and math.isfinite(elapsed)and 0<=elapsed<=end-begin,'generation interval shorter than pinned job receipt')
        require(row['receipt_sha256']==sha(raw),'generation clock detached from actual command receipt');prior=end
    return origin,prior


def bind_metadata_context(bundle,spec,artifacts,bypath,snapshot,parameters,argv,review,catalog,environment):
    """Bind the reader's fixed sibling context to the real compile1 closure.

    The six-argument source-pinned reader can validate the bytes it sees, but
    cannot attest that auxiliary inputs were present before the first compile.
    This pure join uses the already authenticated artifact and initial maps.
    """
    context_path=str(PurePosixPath(argv[3]).with_name('metadata-context.json'))
    require(context_path in bypath,'missing fixed metadata sibling context artifact')
    member,row=bypath[context_path]
    require(row['kind']=='evidence'and spec['initial_inputs'].get(context_path)==row['sha256']and spec['source_pins'].get(context_path)==row['sha256'],'metadata context not fixed in complete initial/source inputs')
    identity=snapshot['paths'][context_path]
    require(identity['kind']=='regular'and identity['canonical_path']==context_path,'metadata context is not canonical regular input')
    context=strict_json(bundle[member])
    fields(context,('schema','reader_source_member','reader_source_path','reader_source_sha256','reader_review','auxiliary_inputs','origins','cwd','stdlib','helper'))
    require(context['schema']=='hol_stage2_metadata_context_v2','wrong exact metadata context schema')
    require(context['reader_source_member']==review['reader_source_member']and context['reader_source_path']==argv[3]and context['reader_source_sha256']==review['reader_source_sha256'],'metadata context selects another source')
    review_member=spec['metadata_source_review_member'];review_artifact=artifacts[review_member]
    require(context['reader_review']=={'path':review_artifact['path'],'sha256':review_artifact['sha256']},'metadata context selects another source review')
    require(context['origins']=={name:artifacts[name]['origin']for name in catalog['artifacts']},'metadata origin classification is not the authenticated artifact origin')
    require(context['cwd']==spec['cwd']==parameters['build']and context['stdlib']==parameters['stdlib'],'metadata context changes build or standard-library path')
    auxiliary=context['auxiliary_inputs'];require(type(auxiliary)is dict and auxiliary,'missing complete metadata auxiliary inputs')
    for path,entry in auxiliary.items():
        absolute(path);fields(entry,('sha256','kind'));digest(entry['sha256'])
        require(path in bypath and entry=={'sha256':bypath[path][1]['sha256'],'kind':bypath[path][1]['kind']},'metadata auxiliary source/byte/kind differs from complete artifact map')
        require(spec['initial_inputs'].get(path)==entry['sha256'],'metadata auxiliary input was absent before compile1')
        if entry['kind']in('source','ml','evidence'):
            require(spec['source_pins'].get(path)==entry['sha256'],'metadata auxiliary source/review is missing from source controls')
    require(context_path not in auxiliary and argv[5]not in auxiliary,'self-hashed context or preseeded postcompile catalog')
    for path,pin in ((argv[3],review['reader_source_sha256']),(review_artifact['path'],review_artifact['sha256']),(argv[0],bypath[argv[0]][1]['sha256'])):
        require(path in auxiliary and auxiliary[path]['sha256']==pin,'metadata source/review/interpreter absent from auxiliary initial closure')
    helper=fields(context['helper'],('runtime','toplevel','archive','source','include_directory','environment'))
    prefix=PurePosixPath(parameters['prefix']);stdlib=PurePosixPath(parameters['stdlib'])
    expected=(('runtime',str(prefix/'bin/ocamlrun'),'elf'),('toplevel',str(prefix/'bin/ocaml'),'toolchain_file'),('archive',str(stdlib/'compiler-libs/ocamlcommon.cma'),'cma'))
    for key,path,kind in expected:
        require(helper[key]==path and path in auxiliary and auxiliary[path]['kind']==kind and bypath[path][1]['origin']=='toolchain','metadata helper changed fixed selected toolchain executable/archive origin')
    require(helper['include_directory']==str(stdlib/'compiler-libs')and helper['environment']==environment,'metadata helper search/environment differs from exact compile/link selection')
    helper_path=helper['source'];absolute(helper_path)
    require(helper_path in auxiliary and auxiliary[helper_path]['kind']=='ml'and auxiliary[helper_path]['sha256']=='227d46337414f04982ba5eb38e7f4d4b7f1314c011284fa33151a14e19858ac6','metadata helper is not the reviewed bounded CMI source')
    helper_identity=snapshot['paths'][helper_path]
    require(helper_identity['kind']=='regular'and helper_identity['canonical_path']==helper_path,'metadata helper source is not canonical regular input')
    helper_roots={spec['cwd'],parameters['stdlib'],helper['include_directory']}
    require(helper_roots<=set(snapshot['trees']),'missing complete metadata helper interface-search membership')
    for directory in helper_roots:
        for relative,entry in snapshot['trees'][directory].items():
            if '/'not in relative and relative.endswith(('.cmi','.cmo','.cma','.ml')):
                path=str(PurePosixPath(directory)/relative)
                require(path in bypath,'unbound admitted metadata helper search artifact')
                if relative.endswith('.cmi'):
                    require(bypath[path][1]['kind']=='cmi','metadata helper interface left uninspected')
    return context


def validate_binding_bundle(bundle,expected_anchors):
    """Derive a closed projection; still no activation or proof acceptance.

    Hash anchors must come from separate root-authorized actual observations.
    They are not supplied by this module or by its inert template. The fixed
    historical root/auditor hashes cannot be replaced by fictional fixtures.
    """
    pins=checked_bundle(bundle,expected_anchors)
    spec=strict_json(bundle['binding-spec.json'])
    fields(spec,('schema','artifacts','inventory_member','audit_contract_member','source_plan_member','toolchain_frame_member',
                 'control_template_members','source_members','recipe_parameters','initial_inputs','compile_receipts',
                 'metadata_execution','metadata_expected_command','metadata_source_review_member','native_resolutions',
                 'observation_execution','observation_expected_command','observation_source_review_member','generation_clock_source_review_member',
                 'primitive_providers','baseline_initializer_order','source_pins','cwd','run_directory','nonce','object_paths',
                 'origin_binding_path','provider_binding_path','command','environment','runtime_executable','request_digest_path'))
    require(spec['schema']=='hol_stage2_concrete_binding_spec_v1','wrong concrete binding schema')
    artifacts=spec['artifacts'];require(type(artifacts)is dict and artifacts,'missing exact artifact set')
    require(set(bundle)==BASE_MEMBERS|set(artifacts),'unclassified/missing bundle member')
    for member,row in artifacts.items():
        member_name(member);require(member.startswith('artifacts/'),'artifact outside logical artifact namespace')
        fields(row,('path','sha256','origin','original_path','kind'))
        absolute(row['path']);require(sha(bundle[member])==digest(row['sha256']),'artifact hash mismatch')
        require(row['origin']in('accepted342','toolchain','fresh36','source','native','evidence'),'unknown artifact origin')
        require(row['kind']in('cmi','cmo','cma','bytecode','elf','ml','source','toolchain_file','evidence'),'unknown artifact kind')
        if row['origin']=='accepted342':absolute(row['original_path'])
        else:require(row['original_path']is None,'non-origin artifact claims original path')
    def bound(member,pin=None):
        require(member in artifacts,'required source/metadata artifact absent')
        if pin is not None:require(sha(bundle[member])==pin,'changed frozen source contract')
        return strict_json(bundle[member])
    inventory=bound(spec['inventory_member'],INVENTORY_SHA)
    audit=contract_from_bytes(bundle[spec['audit_contract_member']])
    plan=bound(spec['source_plan_member'],PLAN_SHA)
    frame=bound(spec['toolchain_frame_member'],TOOLCHAIN_SHA)
    require([r['unit']for r in plan['load_rows']]==audit['exact_load_order'],'changed exact35 source plan')
    observation=strict_json(bundle['actual-observations.json'])
    snapshot=validate_observations(observation,artifacts)
    for member,row in artifacts.items():
        physical=snapshot['paths'][snapshot['paths'][row['path']]['canonical_path']]
        require(physical['size']==len(bundle[member]),'observed canonical artifact size differs from exact supplied bytes')
    require(observation['observer_receipt_member']=='observation-job/receipt.json','unbound actual observer terminal receipt')
    bypath={row['path']:(member,row)for member,row in artifacts.items()}
    parameters=spec['recipe_parameters']
    fields(parameters,('build','prefix','core','stdlib','package_dirs','ancestor_builds','dynlink_archive'))
    for key in ('build','prefix','core','stdlib','dynlink_archive'):absolute(parameters[key])
    prefix=PurePosixPath(parameters['prefix'])
    selected={str(PurePosixPath(row['path']).relative_to(prefix)):(name,row)for name,row in artifacts.items()if row['origin']=='toolchain'and PurePosixPath(row['path']).is_relative_to(prefix)}
    require(len(selected)==sum(row['origin']=='toolchain'for row in artifacts.values()),'claimed toolchain origin outside selected exact installation')
    require(set(selected)==set(frame['files']),'not the complete selected toolchain payload membership')
    for relative,expected in frame['files'].items():
        member,row=selected[relative];require(row['sha256']==expected['sha256'],'selected compiler/interface/library bytes changed')
        observed=snapshot['paths'][row['path']]
        require(observed['kind']==expected['kind']and observed['canonical_path']==str(prefix/expected['canonical_relative'])and observed['link_target']==expected['link_target'],'selected toolchain alias differs')
    rows,result,origin=bind_origin(bundle,spec,artifacts,pins['actual-observations.json'])
    require(set(spec['source_members'])=={BOOTSTRAP,*audit['exact_load_order']},'missing/extra staged36 source')
    require(set(spec['control_template_members'])==set(CONTROL_PINS),'missing controls-v4 source template')
    templates={unit:bundle[member]for unit,member in spec['control_template_members'].items()}
    rendered=render_late_controls(templates,spec['run_directory'],spec['nonce'],spec['object_paths'],audit['exact_load_order'])
    planrows={row['unit']:row for row in plan['load_rows']}
    for unit,member in spec['source_members'].items():
        require(member in artifacts and artifacts[member]['kind']=='ml','missing staged mathematical/control source bytes')
        bind_staged_source_path(artifacts[member]['path'],parameters['build'],unit)
        if unit in rendered:require(bundle[member]==rendered[unit],'control is not exact nonce/path-only source rendering')
        else:require(sha(bundle[member])==planrows[unit]['preserved_source_sha256'],'changed one of preserved33 sources')
    # Reuse the reviewed Linux command constructor, changing only authenticated
    # origin object locations and the explicit current installation prefix.
    prior_commands=[dict(row)for row in result['commands']]
    for row in prior_commands:
        if row['label']=='link':row['command']=[origin['current_link_objects'][arg]['path']if arg in origin['current_link_objects']else arg for arg in row['command']]
    env={'PATH':str(prefix/'bin')+':/usr/bin:/bin','OCAMLLIB':str(prefix/'lib/ocaml'),'OCAMLPATH':str(prefix/'lib'),
         'CAML_LD_LIBRARY_PATH':str(prefix/'lib/stublibs'),'HOLLIGHT_DIR':parameters['core'],
         'HOME':str(PurePosixPath(parameters['build'])/'runtime-home'),'TMPDIR':str(PurePosixPath(parameters['build'])/'runtime-tmp'),
         'LANG':'C','LC_ALL':'C','TZ':'UTC'}
    recipe=source_recipe(plan,prior_commands,env,**parameters)
    require(spec['cwd']==parameters['build']and spec['environment']==env and spec['object_paths']==recipe['dynamic_load_object_order'],'changed build/env/fixed load path binding')
    admitted_directories={spec['cwd'],parameters['stdlib']}
    for command in recipe['compile_and_link']:
        argv=command['command']
        admitted_directories.update(argv[i+1]for i,value in enumerate(argv[:-1])if value=='-I')
    require(admitted_directories<=set(snapshot['trees']),'missing complete admitted interface search directory membership')
    preprocessor_inputs=bind_preprocessor_inputs(parameters,artifacts,snapshot['trees'],accepted_parser_origin(result))
    for directory in admitted_directories:
        for relative,entry in snapshot['trees'][directory].items():
            path=str(PurePosixPath(directory)/relative)
            if '/'not in relative and relative.endswith('.cmi'):
                require(path in bypath and bypath[path][1]['kind']=='cmi','admitted interface hidden or left uninspected')
    fresh_outputs={path for row in recipe['compile_and_link']for path in row['outputs']}
    require(type(spec['initial_inputs'])is dict and not fresh_outputs&set(spec['initial_inputs']),'compiled output preseeded as input')
    for path,pin in spec['initial_inputs'].items():require(path in bypath and bypath[path][1]['sha256']==pin,'unobserved initial input')
    essential={row['path']for row in artifacts.values()if row['origin']in('accepted342','toolchain','native')}
    essential|={artifacts[member]['path']for member in spec['source_members'].values()}
    essential|=set(spec['source_pins'])
    require(essential<=set(spec['initial_inputs']),'incomplete compiler/tool/provider/source inputs')
    require(type(spec['compile_receipts'])is list and len(spec['compile_receipts'])==37,'wrong36 compile/1link receipt count')
    growing=dict(spec['initial_inputs']);receipt_pins=[]
    for command,members in zip(recipe['compile_and_link'],spec['compile_receipts']):
        wrapper=command['command'][0];require(wrapper in bypath,'unobserved exact env executable')
        executable={'path':snapshot['paths'][wrapper]['canonical_path'],'sha256':bypath[wrapper][1]['sha256']}
        expected={'command':command['command'],'cwd':spec['cwd'],'outputs':command['outputs'],'seconds':command['seconds'],'executable':executable}
        receipt=pure_job_receipt(bundle,members,expected,growing,snapshot['paths'])
        for path,pin in receipt['outputs'].items():require(path in bypath and bypath[path][1]['sha256']==pin,'fresh compiler output differs from current bytes')
        growing.update(receipt['outputs']);receipt_pins.append(sha(bundle[members['receipt']]))
    executable_path=str(prefix/'bin/ocamlrun');baseline_path=recipe['compile_and_link'][-1]['outputs'][0]
    require(spec['command']==[executable_path,baseline_path]and baseline_path in growing,'runtime does not select exact fresh baseline link output')
    require(executable_path in bypath and bypath[executable_path][1]['kind']=='elf','missing actual native OCaml runtime')
    native=native_relation(bundle,artifacts,spec['native_resolutions'],spec['primitive_providers'],strict_json(bundle['provider-metadata.json']))
    require(bypath[executable_path][0]in native,'unvalidated native runtime dependencies')
    observed=snapshot['paths'][snapshot['paths'][executable_path]['canonical_path']]
    expected_runtime={'path':observed['canonical_path'],'dev':observed['dev'],'ino':observed['ino'],'size':observed['size'],
                      'mtime_ns':observed['mtime_ns'],'ctime_ns':observed['ctime_ns'],'sha256':bypath[executable_path][1]['sha256']}
    require(spec['runtime_executable']==expected_runtime and spec['command'][0]==expected_runtime['path'],'runtime native identity/command differs')
    metadata=strict_json(bundle['provider-metadata.json'])
    review=bound(spec['metadata_source_review_member'])
    fields(review,('schema','reader_source_member','reader_source_sha256','reader_command','complete_fields','source_review_passed','execution_authorized','proof_acceptance','full_port_complete'))
    require(review['schema']=='hol_stage2_metadata_reader_source_review_v1'and review['source_review_passed']is True and review['execution_authorized']is False and review['proof_acceptance']is False and review['full_port_complete']is False,'missing separately reviewed complete metadata reader source')
    require(review['reader_source_member']in artifacts and sha(bundle[review['reader_source_member']])==review['reader_source_sha256'],'metadata reader source changed')
    complete_fields={'unit','cmi_member','code_member','self_crc','interface_imports','required_initializers','global_reads','provided_globals','primitives','primitive_exports','baseline_registry','baseline_initializer_order','code_containers','linkage'}
    require(type(review['complete_fields'])is list and len(review['complete_fields'])==len(complete_fields)and set(review['complete_fields'])==complete_fields,'incomplete extraction contract')
    metadata_expected=spec['metadata_expected_command']
    require(metadata_expected['command']==review['reader_command']and metadata_expected['seconds']==30 and metadata_expected['outputs']==[],'unreviewed metadata execution')
    reader_path=artifacts[review['reader_source_member']]['path']
    # Metadata extraction is a source-pinned isolated Python script, not an
    # arbitrary command merely accompanied by an unused reviewed source file.
    argv=metadata_expected['command']
    require(len(argv)==6 and argv[1:3]==['-I','-B']and argv[3]==reader_path and argv[4]=='--catalog','metadata command does not select exact isolated reader source')
    require(argv[0]in bypath and bypath[argv[0]][1]['kind']=='elf'and argv[5]in bypath,'unobserved interpreter/catalog bytes')
    require(metadata_expected['executable']=={'path':snapshot['paths'][argv[0]]['canonical_path'],'sha256':bypath[argv[0]][1]['sha256']},'metadata executable not bound to observed native origin')
    require(argv[0]in growing and reader_path in growing and argv[5]not in growing,'metadata reader missing or postcompile catalog was preseeded')
    catalog=strict_json(bundle[bypath[argv[5]][0]])
    fields(catalog,('schema','artifacts','baseline_link_command'))
    require(catalog['schema']=='hol_stage2_metadata_catalog_v1'and catalog['artifacts']=={name:{'path':row['path'],'sha256':row['sha256'],'kind':row['kind']}for name,row in artifacts.items()if row['kind']in('cmi','cmo','cma','bytecode','elf')}and catalog['baseline_link_command']==recipe['compile_and_link'][-1]['command'],'metadata reader catalog omits/substitutes artifact or link origin')
    bind_metadata_context(bundle,spec,artifacts,bypath,snapshot,parameters,argv,review,catalog,env)
    growing[argv[5]]=bypath[argv[5]][1]['sha256']
    metadata_receipt=pure_job_receipt(bundle,spec['metadata_execution'],metadata_expected,growing,snapshot['paths'])
    require(bundle[spec['metadata_execution']['log']]==bundle['provider-metadata.json'],'normalized metadata is not the complete authenticated extractor stdout')
    require(metadata['metadata_source_review_sha256']==sha(bundle[spec['metadata_source_review_member']]),'extractor review anchor mismatch')
    units=provider_relation(metadata,artifacts,spec['baseline_initializer_order'],audit['exact_load_order'],inventory['project_source_baseline'])
    bind_preprocessor_units(preprocessor_inputs,metadata)
    link_argv=recipe['compile_and_link'][-1]['command']
    link_search=list(dict.fromkeys([spec['cwd'],*[link_argv[i+1]for i,value in enumerate(link_argv[:-1])if value=='-I'],parameters['stdlib']]))
    bind_linkage(metadata,artifacts,link_argv,baseline_path,spec['baseline_initializer_order'],link_search,snapshot['trees'],parameters['stdlib'])
    for unit,row in units.items():
        if row['origin']=='fresh36':
            require(artifacts[row['cmi_member']]['path']in fresh_outputs and artifacts[row['code_member']]['path']in fresh_outputs,'fresh interface/object not produced by exact36 compiles')
    for unit,path in zip(audit['exact_load_order'],spec['object_paths']):require(artifacts[units[unit]['code_member']]['path']==path,'dynamic path selects wrong unit bytes')
    native_candidates=runtime_native_candidates(native,spec['native_resolutions'],artifacts,snapshot,bypath[executable_path][0],spec['primitive_providers'])
    observation_members=spec['observation_execution']
    require(set(observation_members.values())=={name for name in BASE_MEMBERS if name.startswith('observation-job/')},'wrong separate observer evidence membership')
    observer_expected=spec['observation_expected_command']
    require(observer_expected['seconds']==30 and observer_expected['outputs']==[],'wrong bounded observation job')
    observer_review=bound(spec['observation_source_review_member'])
    fields(observer_review,('schema','reader_source_member','reader_source_sha256','reader_command','required_observations','source_review_passed','execution_authorized','proof_acceptance','full_port_complete'))
    require(observer_review['schema']=='hol_stage2_artifact_observer_source_review_v1'and observer_review['source_review_passed']is True and observer_review['execution_authorized']is False and observer_review['proof_acceptance']is False and observer_review['full_port_complete']is False,'missing separately reviewed complete artifact observer')
    observer_source=observer_review['reader_source_member'];require(observer_source in artifacts and sha(bundle[observer_source])==observer_review['reader_source_sha256'],'artifact observer source changed')
    require(observer_review['required_observations']==['complete_before_after_file_sha256','complete_lstat_identity_and_readlink','derived_canonical_alias_and_ancestor_closure','complete_recursive_directory_membership','no_special_files_or_hardlinks'],'incomplete actual observer contract')
    observer_argv=observer_expected['command']
    require(observer_argv==observer_review['reader_command']and len(observer_argv)==6 and observer_argv[1:3]==['-I','-B']and observer_argv[3]==artifacts[observer_source]['path']and observer_argv[4]=='--catalog','observer command does not select reviewed isolated source')
    require(observer_argv[0]in bypath and bypath[observer_argv[0]][1]['kind']=='elf'and observer_argv[5]in bypath,'unobserved observer executable/catalog')
    observer_catalog=strict_json(bundle[bypath[observer_argv[5]][0]])
    fields(observer_catalog,('schema','files','roots','scope'))
    require(observer_catalog['schema']=='hol_stage2_artifact_observation_catalog_v1'and observer_catalog['files']==sorted(bypath)and observer_catalog['roots']==sorted(snapshot['trees'])and observer_catalog['scope']==observation['scope'],'observer catalog does not select complete artifact/membership scope')
    require(same_json(observer_expected['executable'],{'path':snapshot['paths'][observer_argv[0]]['canonical_path'],'sha256':bypath[observer_argv[0]][1]['sha256']}),'observer interpreter lacks actual origin')
    observer=pure_job_receipt(bundle,observation_members,observer_expected,{row['path']:row['sha256']for row in artifacts.values()},snapshot['paths'])
    require(bundle[observation_members['log']]==bundle['actual-observations.json'],'actual observations are not complete authenticated observer stdout')
    clock=strict_json(bundle['generation-clock.json'])
    clock_review=bound(spec['generation_clock_source_review_member'])
    fields(clock_review,('schema','producer_source_member','producer_source_sha256','producer_executable_member','required_observations','source_review_passed','execution_authorized','proof_acceptance','full_port_complete'))
    require(clock_review['schema']=='hol_stage2_generation_clock_source_review_v1'and clock_review['source_review_passed']is True and clock_review['execution_authorized']is False and clock_review['proof_acceptance']is False and clock_review['full_port_complete']is False,'missing reviewed generation-clock producer')
    producer_source=clock_review['producer_source_member'];producer_executable=clock_review['producer_executable_member']
    require(producer_source in artifacts and sha(bundle[producer_source])==clock_review['producer_source_sha256']and artifacts[producer_source]['path']in spec['initial_inputs'],'clock producer source not fixed before first compile')
    require(producer_executable in artifacts and artifacts[producer_executable]['kind']=='elf'and artifacts[producer_executable]['path']in spec['initial_inputs'],'clock producer executable lacks actual initial origin')
    require(clock_review['required_observations']==['same_boot_id_before_after_every_job','same_producer_pid_start_executable','CLOCK_MONOTONIC_before_first_compile','serial_before_after_all_39_jobs','exact_complete_terminal_receipt_hashes','no_hidden_generation_gaps'],'incomplete generation clock capture contract')
    job_members=spec['compile_receipts']+[spec['metadata_execution'],observation_members]
    origin_time,prior=validate_generation_clock(clock,[bundle[m['receipt']]for m in job_members],sha(bundle[spec['generation_clock_source_review_member']]),artifacts[producer_executable]['sha256'])
    provider={'schema':'hol_stage2_current_provider_binding_v1','actual_observations_sha256':pins['actual-observations.json'],
              'metadata_sha256':pins['provider-metadata.json'],
              'metadata_receipt_sha256':sha(bundle[spec['metadata_execution']['receipt']]),'compile_receipt_sha256s':receipt_pins,
              'direct_preprocessor_objects':preprocessor_inputs,
              'unit_descriptors':metadata['units'],'baseline_initializer_order':metadata['baseline_initializer_order'],
              'baseline_units':metadata['baseline_registry'],'load_units':audit['exact_load_order'],'native_dependencies':native,
              'native_resolutions':spec['native_resolutions'],'primitive_providers':spec['primitive_providers'],
              'runtime_native_candidates':native_candidates,'requires_runtime_native_attestation':True,
              'native_loader_selection_claimed_from_static_SONAMEs':False,
              'proof_acceptance':False,'full_port_complete':False}
    require(same_json(strict_json(bundle['provider-binding.json']),provider),'provider binding not derived from authenticated closure')
    source_pins=spec['source_pins'];require(type(source_pins)is dict and source_pins,'missing complete source-control pins')
    for path,pin in source_pins.items():require(path in bypath and bypath[path][1]['sha256']==pin,'unobserved source-control pin')
    required_source_members=set(spec['source_members'].values())|set(spec['control_template_members'].values())|{review['reader_source_member'],observer_source,producer_source,spec['metadata_source_review_member'],spec['observation_source_review_member'],spec['generation_clock_source_review_member'],spec['inventory_member'],spec['audit_contract_member'],spec['source_plan_member'],spec['toolchain_frame_member']}
    require(all(source_pins.get(artifacts[member]['path'])==artifacts[member]['sha256']for member in required_source_members),'incomplete exact source/control/extractor closure')
    for name,pin in {**plan['helpers'],**plan['supervisor_source_pins']}.items():
        matches=[path for path,value in source_pins.items()if PurePosixPath(path).name==PurePosixPath(name).name and value==pin]
        require(len(matches)==1,'missing/ambiguous frozen helper source pin')
    exact={'schema':'hol_stage2_exact_request_v1','nonce':spec['nonce'],'run_directory':spec['run_directory'],
           'cwd':spec['cwd'],'command':spec['command'],'environment':env,'runtime_executable':expected_runtime,
           'baseline_bytecode':{'path':baseline_path,'sha256':growing[baseline_path]},
           'ordered_objects':[{'unit':unit,'path':path,'sha256':growing[path]}for unit,path in zip(audit['exact_load_order'],spec['object_paths'])],
           'source_pins':source_pins,'origin_binding_sha256':sha(bundle['origin-binding.json']),
           'provider_binding_sha256':sha(bundle['provider-binding.json']),
           'policy':{'runtime_seconds':1200,'generation_seconds':7200,'rss_cap_bytes':2**30,'reserve_bytes':7*2**30,'disk_floor_bytes':8*2**30,'sampling_seconds':0.1}}
    require(bundle['exact-request.json']==canonical(exact)+b'\n','noncanonical or incomplete exact request')
    request_digest=sha(bundle['exact-request.json']);late=(spec['nonce']+'\n'+request_digest+'\n').encode()
    require(spec['request_digest_path']==str(absolute(spec['run_directory'])/'request-digest.txt'),'late request file outside fixed run directory')
    require(spec['request_digest_path']not in growing and spec['request_digest_path']not in bypath,'late request descriptor overwrites or preseeded in compiler closure')
    inputs=dict(growing);inputs[spec['request_digest_path']]=sha(late)
    for name,key in (('origin-binding.json','origin_binding_path'),('provider-binding.json','provider_binding_path')):
        absolute(spec[key]);require(spec[key]not in inputs,'binding descriptor overwrites an existing input');inputs[spec[key]]=sha(bundle[name])
    identities=runtime_artifact_identities(inputs,artifacts,snapshot,bundle)
    return {'schema':'hol_stage2_validated_byte_binding_projection_v1','baseline_state':rows,'baseline_state_sha256':mapping_sha(rows),
            'baseline_units':metadata['baseline_registry'],'load_units':audit['exact_load_order'],
            'runtime_executable':expected_runtime,'command':spec['command'],'cwd':spec['cwd'],'run_directory':spec['run_directory'],'environment':env,
            'inputs':inputs,'source_pins':source_pins,'artifact_binding_sha256':mapping_sha(pins),
            'artifact_input_path_identities':identities,
            'origin_binding_path':spec['origin_binding_path'],'origin_binding_sha256':sha(bundle['origin-binding.json']),
            'provider_binding_path':spec['provider_binding_path'],'provider_binding_sha256':sha(bundle['provider-binding.json']),
            'nonce':spec['nonce'],'request_digest':request_digest,'exact_request_sha256':request_digest,
            'request_digest_path':spec['request_digest_path'],'request_digest_file_sha256':sha(late),
            'generation_started_monotonic':origin_time,'generation_boot_id':clock['boot_id'],
            'generation_binding_finished_monotonic':prior,
            'generation_clock_sha256':pins['generation-clock.json'],'runtime_native_files':native_candidates,
            'requires_runtime_native_attestation':True,
            'proof_acceptance':False,'full_port_complete':False}
