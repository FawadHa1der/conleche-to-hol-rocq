"""Advisory identity-width collection. No selected payload contents are opened.

Only root executes main after source review. Synthetic tests inject lstat.
Widths describe one advisory pass, never race-free identity or launch admission.
"""
import datetime,hashlib,json,os,re,stat,sys
from pathlib import Path,PurePosixPath
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence'
SELF=E/'persistent-string-promotion-v13-advisory-identity-width-source-v1/observe.py'
OUTPUT=E/'persistent-string-promotion-v13-advisory-identity-width-observation-v1'
OBS=E/'persistent-string-promotion-boundary-selection-v10-draft/source-resolution-observation-v1'
DECLARATION={'path':str(OBS/'declaration.json'),'sha256':'9bf8e5511c451c00be6143ba69927498a30493ff12f9e69336b184ccae0295dd'}
CENSUS={'path':str(OBS/'stat-census.json'),'sha256':'b9183dfb4e33e6e648e257fb4f9961b568f9a8441ec32c57b1abd32eb8d02a63'}
ROOT_OBSERVATION={'path':str(C/'persistent-string-promotion-v13-initial-selection-root-source-observation-v1.json'),'sha256':'66f06d30745297cb98a37c43d60b842473e04daa9e435e79f71aebe197c0e2d1'}
LEAF_FIELDS=('mode','uid','gid','dev','ino','nlink','size','mtime_ns','ctime_ns')
PARENT_FIELDS=('mode','dev','ino','nlink')
FALSE={'physical_identity_or_current_absence_accepted':False,'current_payload_hashes_verified':False,'runtime_binding_or_history_issued':False,'complete_later_U_K_R_counted':False,'final_phase_budget_admitted':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
MAX_FILES=16384;MAX_LEAF=268435456;MAX_TOTAL=2147483648
PROVIDER_PHYSICAL_MAX=1947615720

def need(value,message):
    if not value:raise ValueError(message)

def encode(value):
    return (json.dumps(value,sort_keys=True,separators=(',',':'),allow_nan=False)+'\n').encode()

def digest(raw):return hashlib.sha256(raw).hexdigest()

def now():return datetime.datetime.now(datetime.timezone.utc).isoformat()

def source_read(descriptor):
    need(type(descriptor)is dict and set(descriptor)=={'path','sha256'},'source metadata descriptor')
    path=Path(descriptor['path']);sha=descriptor['sha256']
    need(path.is_absolute()and str(path)==descriptor['path']and path.is_relative_to(C),'finite source metadata domain')
    need(type(sha)is str and re.fullmatch('[0-9a-f]{64}',sha)is not None,'exact source metadata SHA')
    fd=os.open(path,os.O_RDONLY|os.O_NONBLOCK|os.O_NOFOLLOW)
    try:
        before=os.fstat(fd);need(stat.S_ISREG(before.st_mode)and 0<=before.st_size<=32*2**20,'bounded regular source metadata')
        with os.fdopen(fd,'rb',closefd=False)as stream:raw=stream.read(before.st_size+1)
        after=os.fstat(fd)
        need(tuple(getattr(before,'st_'+k)for k in LEAF_FIELDS)==tuple(getattr(after,'st_'+k)for k in LEAF_FIELDS),'source metadata fd stable during read')
        need(len(raw)==before.st_size and digest(raw)==sha,'exact bounded source metadata bytes')
        return raw
    finally:os.close(fd)

def integer_widths(snapshot,fields):
    result=[]
    for name in fields:
        value=getattr(snapshot,'st_'+name)
        need(type(value)is int,'exact native stat integer '+name)
        result.append(len(str(value)))
    return result

def selected_paths(pins,sizes):
    need(type(pins)is dict and type(sizes)is dict and pins.keys()==sizes.keys()and 0<len(pins)<MAX_FILES,'exact finite initial map with history slot')
    paths=sorted(pins);parents=set()
    for p in paths:
        need(type(p)is str and p.startswith('/')and str(PurePosixPath(p))==p and '..'not in PurePosixPath(p).parts and '\x00'not in p and '\\'not in p,'canonical selected path')
        need(type(pins[p])is str and re.fullmatch('[0-9a-f]{64}',pins[p])is not None,'exact selected digest declaration')
        need(type(sizes[p])is int and 0<=sizes[p]<=MAX_LEAF,'bounded advisory byte size')
        parents.update(str(parent)for parent in PurePosixPath(p).parents)
    need(not(set(paths)&parents),'selected regular leaves and directory ancestors disjoint')
    need(sum(sizes.values())<=MAX_TOTAL,'advisory sum within unchanged physical cap')
    return paths,sorted(parents)

def collect_widths(pins,sizes,lstat):
    """lstat exactly each selected leaf and each unique ancestor once."""
    paths,parents=selected_paths(pins,sizes);parent_widths=[];leaf_widths=[]
    for p in parents:
        current=lstat(p)
        need(stat.S_ISDIR(current.st_mode),'observed canonical ancestor must be a real directory')
        parent_widths.append(integer_widths(current,PARENT_FIELDS))
    for p in paths:
        current=lstat(p)
        need(stat.S_ISREG(current.st_mode)and current.st_nlink==1,'observed single-link regular selected leaf')
        need(type(current.st_size)is int and current.st_size==sizes[p],'advisory size unchanged from reviewed SC census')
        leaf_widths.append(integer_widths(current,LEAF_FIELDS))
    return {'schema':'promotion_v13_advisory_identity_decimal_widths_v1','declaration':dict(DECLARATION),'prior_size_census':dict(CENSUS),
      'leaf_identity_fields':list(LEAF_FIELDS),'parent_identity_fields':list(PARENT_FIELDS),
      'sorted_leaf_paths_sha256':digest(encode(paths)),'sorted_unique_ancestor_paths_sha256':digest(encode(parents)),
      'leaf_count':len(paths),'unique_ancestor_count':len(parents),'physical_bytes_stat_only':sum(sizes.values()),
      'leaf_identity_decimal_widths':leaf_widths,'unique_ancestor_identity_decimal_widths':parent_widths,
      'payload_stat_calls':len(paths)+len(parents),'source_metadata_bootstrap_fstats_not_in_payload_stat_count':True,
      'complete_identity_values_or_paths_duplicated':False,'single_advisory_lstat_pass_only':True,**FALSE}

def modeled_identity(widths,fields):
    need(type(widths)is list and len(widths)==len(fields)and all(type(w)is int and w>0 for w in widths),'exact decimal-width vector')
    # Numerals preserve encoded widths only; they are never claimed identities.
    return {name:10**(width-1)for name,width in zip(fields,widths)}

def encoded_size(value):
    return sum(len(part.encode())for part in json.JSONEncoder(sort_keys=True,separators=(',',':'),allow_nan=False).iterencode(value))+1

def serializer_lengths_from_widths(pins,sizes,widths):
    paths,ancestor_paths=selected_paths(pins,sizes)
    need(widths['leaf_identity_fields']==list(LEAF_FIELDS)and widths['parent_identity_fields']==list(PARENT_FIELDS),'exact inherited stat identity field orders')
    need(widths['leaf_count']==len(paths)and widths['unique_ancestor_count']==len(ancestor_paths)and widths['physical_bytes_stat_only']==sum(sizes.values()),'exact advisory width census')
    need(widths['sorted_leaf_paths_sha256']==digest(encode(paths))and widths['sorted_unique_ancestor_paths_sha256']==digest(encode(ancestor_paths)),'exact independently derived path orders')
    need(len(widths['leaf_identity_decimal_widths'])==len(paths)and len(widths['unique_ancestor_identity_decimal_widths'])==len(ancestor_paths),'complete width vectors')
    parent_models={p:modeled_identity(v,PARENT_FIELDS)for p,v in zip(ancestor_paths,widths['unique_ancestor_identity_decimal_widths'])}
    leaf_models={p:modeled_identity(v,LEAF_FIELDS)for p,v in zip(paths,widths['leaf_identity_decimal_widths'])}
    inventory={};reads={};canonical={}
    for p in paths:
        sha=pins[p];identity=leaf_models[p]
        need(len(str(identity['size']))==len(str(sizes[p])),'size width agrees with independently authenticated advisory census')
        ancestors={str(parent):parent_models[str(parent)]for parent in reversed(PurePosixPath(p).parents)}
        inventory[p]={'path':p,'expected_sha256':sha,'identity':identity,'ancestors':ancestors}
        reads[p]={'path':p,'expected_sha256':sha,'bytes_observed':identity['size'],'observed_sha256':sha,'completed':True,'identity':identity,'ancestors':ancestors,'error':None}
        canonical[p]={'path':p,'expected_sha256':sha,'bytes_observed':identity['size'],'observed_sha256':sha,'before_identity':identity,'opened_identity':identity,'after_fd_identity':identity,'after_identity':identity,'parents_before':ancestors,'parents_after':ancestors,'completed':True,'error':None,'cleanup_error':None}
    closure={'schema':'persistent_string_promotion_boundary_canonical_identity_closure_v1','leaf_identities':leaf_models,'parent_identities':parent_models,'completed':True,'error':None,'leaf_count':len(paths),'parent_count':len(ancestor_paths)}
    physical={'schema':'persistent_string_promotion_boundary_independent_canonical_capture_v1','file_count':len(paths),'total_bytes':sum(sizes.values()),'input_refs':pins,'leaf_identities':leaf_models,'parent_identities':parent_models,'first_reads':canonical,'second_reads':canonical,'final_identity_closure':closure,'two_complete_independently_opened_reads':True,'second_read_bytes_equal_retained_first_read':True,'physical_canonical_identity_observed':True,'archive_decoded':False,'compiler_launch_authorized':False,'proof_acceptance':False,'full_port_complete':False}
    pinmap=encoded_size(pins);inv=encoded_size(inventory);journal=sum(encoded_size(row)for row in reads.values());capture=encoded_size(physical)
    five=inv+2*journal+2*pinmap
    return {'schema':'promotion_v13_advisory_width_serializer_arithmetic_v1','file_count':len(paths),'physical_bytes_stat_only':sum(sizes.values()),
      'compact_pinmap_bytes':pinmap,'compact_inventory_bytes':inv,'each_compact_jsonl_bytes':journal,
      'five_capture_metadata_bytes_for_observed_widths':five,'boundary_capture_shape_for_same_SC_paths_and_observed_widths':capture,
      'provider_margin_before_history_and_later_controls':PROVIDER_PHYSICAL_MAX-sum(sizes.values()),
      'provider_margin_after_only_five_capture_metadata_files_for_observed_widths':PROVIDER_PHYSICAL_MAX-sum(sizes.values())-five,
      'scope':'Exact encoding lengths for successful record shapes using advisory observed integer widths, not future capture output bytes. Every nested identity/ancestor copy included. No modeled rows emitted.',
      'boundary_final_U_K_R_growth_counted':False,'failure_metadata_or_heap_bounds_proved':False,**FALSE}

def write_new(path,raw):
    with path.open('xb')as stream:stream.write(raw);stream.flush();os.fsync(stream.fileno())
    return {'path':str(path),'sha256':digest(raw)}

def main(argv):
    need(len(argv)==2 and Path(argv[0])==SELF,'canonical source and exact source SHA arguments')
    started=now();source={'path':str(SELF),'sha256':argv[1]};source_read(source)
    declaration=json.loads(source_read(DECLARATION));census=json.loads(source_read(CENSUS));root=json.loads(source_read(ROOT_OBSERVATION))
    need(root['source_observation_checked']is True and root['runtime_admission']is False and root['declaration']==DECLARATION and root['stat_census']==CENSUS,'exact root-reviewed source observation joins')
    need(all(record['proof_acceptance']is record['full_port_complete']is False for record in (declaration,census,root)),'source observation grants no proof authority')
    pins=declaration['input_refs'];rows=census['rows']
    need(type(rows)is dict and rows.keys()==pins.keys()and all(row['declared_sha256']==pins[p]for p,row in rows.items()),'complete advisory census declarations')
    sizes={p:row['size']for p,row in rows.items()}
    widths=collect_widths(pins,sizes,os.lstat)
    need(widths['leaf_count']==root['input_count']==15714 and widths['physical_bytes_stat_only']==root['physical_bytes_stat_only']==1879111469,'exact current initial census unchanged by advisory width pass')
    lengths=serializer_lengths_from_widths(pins,sizes,widths)
    OUTPUT.mkdir(exist_ok=False)
    output_refs={'identity-widths.json':write_new(OUTPUT/'identity-widths.json',encode(widths)),'serializer-lengths.json':write_new(OUTPUT/'serializer-lengths.json',encode(lengths))}
    provenance={'schema':'promotion_v13_advisory_identity_width_observation_v1','started_utc':started,'finished_utc':now(),'source':source,'declaration':dict(DECLARATION),'prior_size_census':dict(CENSUS),'root_source_observation':dict(ROOT_OBSERVATION),'outputs':output_refs,
      'actual_advisory_width_stat_completed':True,'native_payload_contents_opened_or_hashed':False,'stat_targets':'exact selected SC leaves and unique directory ancestors; separate fixed source/metadata bootstrap fstats',
      'optional_source_provenance_not_implicitly_runtime_U':True,'widths_not_race_free_identity_protocol':True,**FALSE}
    provenance_ref=write_new(OUTPUT/'provenance.json',encode(provenance))
    print(json.dumps({'provenance':provenance_ref,'leaf_count':widths['leaf_count'],'unique_ancestors':widths['unique_ancestor_count'],'physical_bytes':widths['physical_bytes_stat_only'],'five_capture_metadata_bytes':lengths['five_capture_metadata_bytes_for_observed_widths'],'remaining_before_H_and_other_U_K_R':lengths['provider_margin_after_only_five_capture_metadata_files_for_observed_widths'],'phase_admitted':False,'full_port_complete':False},sort_keys=True))

if __name__=='__main__':main(sys.argv)
