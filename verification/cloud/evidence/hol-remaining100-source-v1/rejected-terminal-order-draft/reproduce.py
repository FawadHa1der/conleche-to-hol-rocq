"""Fixture-only reproduction of the unfrozen draft terminal-order gap."""
import importlib.util,json,tempfile
from pathlib import Path
spec=importlib.util.spec_from_file_location('rejected_snapshot',Path(__file__).with_name('hol_remaining100_snapshot_v1.py'));m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m)
with tempfile.TemporaryDirectory()as tmp:
 root=Path(tmp);(root/'original').write_text('original');s=m.Snapshot();s.tree(root)
 before=m.identity;triggered=False
 # With no ancestor '/' inside the watched tree, the second root '/' identity
 # call during finish is in its final path loop, after the inventory loop.
 count=0
 def late(path):
  global count,triggered
  if path==Path('/'):
   count+=1
   if count==4:
    (root/'unlisted.cmi').write_text('late');triggered=True
  return before(path)
 m.identity=late
 # More robust exact phase trigger: inventory returns before the path loop.
 old_inventory=s.inventory;inventory_finished=False
 def capture(path):
  global inventory_finished
  answer=old_inventory(path);inventory_finished=True;return answer
 s.inventory=capture
 def after_inventory(path):
  global triggered
  if inventory_finished and not triggered:
   (root/'unlisted.cmi').write_text('late');triggered=True
  return before(path)
 m.identity=after_inventory
 s.finish()
 assert triggered and (root/'unlisted.cmi').exists()
 print(json.dumps({'draft_accepted_persistent_late_unlisted_file':True,'proof_processes_or_locks':False,'actual_evidence_read':False,'scope':'Rejected unfrozen snapshot draft only; no proof acceptance.'}))
