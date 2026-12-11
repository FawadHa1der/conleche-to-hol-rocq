"""Pure conditional serializer lengths. Never emits fictional observation rows.

All modeled identity rows stay in memory; only byte counts and assumptions return.
Inputs are externally authenticated declarations and advisory stat-census rows.
"""
import json
import re
from pathlib import PurePosixPath

IDENTITY_FIELDS=('mode','uid','gid','dev','ino','nlink','size','mtime_ns','ctime_ns')
PARENT_FIELDS=('mode','dev','ino','nlink')
UINT64_MAX=18446744073709551615

def encoded_size(value,pretty=False):
    encoder=json.JSONEncoder(sort_keys=True,indent=2 if pretty else None,
      separators=None if pretty else(',',':'),allow_nan=False)
    return sum(len(part.encode())for part in encoder.iterencode(value))+1

def conditional_lengths(pins,rows):
    if type(pins)is not dict or type(rows)is not dict or not pins or pins.keys()!=rows.keys():
        raise ValueError('same complete declaration and advisory census map')
    for path,sha in pins.items():
        if type(path)is not str or str(PurePosixPath(path))!=path or not path.startswith('/')or '..'in PurePosixPath(path).parts:
            raise ValueError('canonical declared path')
        if type(sha)is not str or re.fullmatch('[0-9a-f]{64}',sha)is None:
            raise ValueError('exact declared SHA')
        row=rows[path]
        if type(row)is not dict or row.get('declared_sha256')!=sha or type(row.get('size'))is not int or row['size']<0:
            raise ValueError('exact declared SHA and advisory size')
    total=sum(row['size']for row in rows.values())
    forecasts={}
    for variant in ('minimum_valid_field_width_with_advisory_sizes','conditional_20_digit_unsigned_field_width'):
        inventory={};reads={};canonical={};leafids={};parents={}
        for path,sha in sorted(pins.items()):
            if variant=='minimum_valid_field_width_with_advisory_sizes':
                identity={'mode':32768,'uid':0,'gid':0,'dev':0,'ino':0,'nlink':1,'size':rows[path]['size'],'mtime_ns':0,'ctime_ns':0}
                parent={'mode':16384,'dev':0,'ino':0,'nlink':1}
            else:
                identity={key:UINT64_MAX for key in IDENTITY_FIELDS}
                parent={key:UINT64_MAX for key in PARENT_FIELDS}
            ancestors={str(p):dict(parent)for p in reversed(PurePosixPath(path).parents)}
            parents.update(ancestors);leafids[path]=identity
            inventory[path]={'path':path,'expected_sha256':sha,'identity':identity,'ancestors':ancestors}
            reads[path]={'path':path,'expected_sha256':sha,'bytes_observed':identity['size'],'observed_sha256':sha,'completed':True,'identity':identity,'ancestors':ancestors,'error':None}
            canonical[path]={'path':path,'expected_sha256':sha,'bytes_observed':identity['size'],'observed_sha256':sha,'before_identity':identity,'opened_identity':identity,'after_fd_identity':identity,'after_identity':identity,'parents_before':ancestors,'parents_after':ancestors,'completed':True,'error':None,'cleanup_error':None}
        closure={'schema':'persistent_string_promotion_boundary_canonical_identity_closure_v1','leaf_identities':leafids,'parent_identities':parents,'completed':True,'error':None,'leaf_count':len(pins),'parent_count':len(parents)}
        physical={'schema':'persistent_string_promotion_boundary_independent_canonical_capture_v1','file_count':len(pins),'total_bytes':total,'input_refs':pins,'leaf_identities':leafids,'parent_identities':parents,'first_reads':canonical,'second_reads':canonical,'final_identity_closure':closure,'two_complete_independently_opened_reads':True,'second_read_bytes_equal_retained_first_read':True,'physical_canonical_identity_observed':True,'archive_decoded':False,'compiler_launch_authorized':False,'proof_acceptance':False,'full_port_complete':False}
        pinmap=encoded_size(pins);inv=encoded_size(inventory);journal=sum(encoded_size(row)for row in reads.values());cap=encoded_size(physical)
        forecasts[variant]={'file_count':len(pins),'distinct_parent_paths':len(parents),
          'compact_pinmap_bytes':pinmap,'compact_inventory_bytes':inv,'each_compact_jsonl_bytes':journal,
          'inventory_two_journals_two_pinmaps_bytes':inv+2*journal+2*pinmap,
          'compact_boundary_capture_shape_for_same_path_set_bytes':cap,
          'within_existing128MiB_boundary_metadata_cap_for_this_modeled_path_set':cap<=128*2**20,
          'identity_values_are_actual_observations':False,'modeled_rows_or_success_reports_emitted':False}
    return {'schema':'promotion_v13_conditional_serializer_lengths_v1','forecasts':forecasts,
      'scope':'Exact encoding lengths for stated modeled fields on actual declared paths/advisory sizes. This is initial SC only; boundary U/K/R growth is unbound.',
      'width_envelope_condition':'All modeled identity integers must serialize in at most20 unsigned decimal digits. This conditional width assumption is not an observed filesystem or hard future bound.20-digit size/mode values need not be valid filesystem identities.',
      'schemas':'Exact inventory/read/canonical-capture shapes from frozen sources; targeted compact serializer only. Journals were already compact; pretty history/preparation/gate unchanged.',
      'complete_actual_identity_rows_supplied':False,'all_later_controls_counted':False,
      'current_payload_contents_read':False,'actual_capture_or_summary_called':False,
      'phase_budget_admitted':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
