"""Finite author packet pin validation; source/control only, no nested runtime traversal."""
from pathlib import Path
import hashlib,json
C=Path('/workspace/conleche-to-hol-rocq/verification/cloud');E=C/'evidence';H=E/'persistent-string-promotion-boundary-preparation-source-v3';I=E/'persistent-string-promotion-boundary-preparation-independent-source-v3'
refs=[(H/'manifest.json','66ffaa1a5ccdeea31b1671b4a7cf7719099e292a22f0d938c2267580fdba7435'),(H/'freeze.json','f8bad734df3bd53d0fc7eed07345a741ff9ca261feef460bf1d5a8ebeff1856f'),(C/'persistent-string-promotion-boundary-preparation-source-candidate-v3.json','246b7f6f856b71e401ae178b40fd757915ace986e0638d6aac10aad7c613b9df'),(E/'persistent-string-promotion-boundary-preparation-source-freeze-collection-v3.json','a40dd675d4672ae36e660aa025dde5aae586059327a6cc35cb151a3f3f14b7ad')]
checked={}
for record_path,record_digest in refs:
 raw=record_path.read_bytes();assert hashlib.sha256(raw).hexdigest()==record_digest;checked[str(record_path)]=record_digest
 if record_path.name=='manifest.json':
  manifest=json.loads(raw);assert len(manifest['checked_files'])==35
  for source_label,source_digest in manifest['checked_files'].items():
   leaf=Path(source_label);assert leaf.is_file()and not leaf.is_symlink()and leaf.stat().st_size<=64*2**20
   assert hashlib.sha256(leaf.read_bytes()).hexdigest()==source_digest;checked[source_label]=source_digest
 if record_path.name=='persistent-string-promotion-boundary-preparation-source-candidate-v3.json':
  candidate=json.loads(raw)
  for flag in ('ready','execution_authorization','compiler_launch_authorized','proof_acceptance','full_port_complete'):assert candidate[flag]is False
  for key in ('actual_command_request','actual_root_request','actual_tool_terminal_collection','actual_fixed_outputs'):assert candidate[key]is None
r={'schema':'persistent_string_promotion_capture_v3_independent_author_packet_check_v1','checked_files':dict(sorted(checked.items())),'author_manifest_entry_count':35,'all_pins_verified':True,'actual_candidate_values_inert':True,'nested_runtime_refs_followed':False,'proof_acceptance':False,'full_port_complete':False}
p=I/'source-packet-check.json';p.open('x').write(json.dumps(r,sort_keys=True,indent=2)+'\n');print(json.dumps({'verified_files':len(checked),'sha256':hashlib.sha256(p.read_bytes()).hexdigest()}))
