"""Finite repository-only integrity/excerpt checks for the independent F8 design review.
No compilation, proof execution, runtime/provider inspection, or author mutation.
"""
import hashlib
import json
import os
from pathlib import Path
import stat
import sys

OUT=Path(__file__).resolve().parent;CLOUD=OUT.parents[1];REPO=CLOUD.parent.parent
def sha(b):return hashlib.sha256(b).hexdigest()
def read(p):
    assert p.resolve(strict=True)==p and stat.S_ISREG(p.lstat().st_mode)
    assert REPO in p.parents
    return p.read_bytes()
def write(p,obj):
    with p.open('x')as f:json.dump(obj,f,indent=2,sort_keys=True);f.write('\n')
def deny(event,args):
    if event in ('subprocess.Popen','os.system','os.fork','os.posix_spawn'):raise AssertionError('source review only')
    if event in ('open','os.scandir','os.listdir')and args and isinstance(args[0],(str,bytes,os.PathLike)):
        p=Path(os.path.abspath(os.fsdecode(args[0])));assert p==REPO or REPO in p.parents
sys.addaudithook(deny)

candidate=CLOUD/'name-promotion-actual-f8-source-design-v1.json'
doc=CLOUD/'NAME_PROMOTION_ACTUAL_F8_DESIGN_V1.md'
author=CLOUD/'evidence/name-promotion-actual-f8-design-v1'
pins={str(candidate):'89e846895081e6b762ec43b8aff1533f04d110a3c979df3f4187ce4d274acb05',
 str(doc):'9b49738d79073e1625952b3976472eac97a5f0ae88bee9ebe907ec89259ed8f3',
 str(author/'manifest.json'):'51931e3814cb7538069057736d046cedd5869876f8af47660ce1c145ba23e317'}
for p,h in pins.items():assert sha(read(Path(p)))==h
manifest=json.loads(read(author/'manifest.json'));pins.update(manifest['files'])
candidate_inputs=json.loads(read(author/'inputs-before.json'))
assert candidate_inputs==json.loads(read(author/'inputs-after.json'))and len(candidate_inputs)==53
pins.update(candidate_inputs)
old_map=json.loads(read(CLOUD/'name-promotion-control-f7-linux-source-pins-v1.json'))
additional=['AguaL','AguaLArenaMemoFindFunction','AguaLArenaTypedNameRank','AguaLArenaNameReflag','AguaLArenaHandle']
for name in additional:pins[str(REPO/'rocq'/(name+'.v'))]=old_map[name]
before={p:sha(read(Path(p)))for p in pins}
assert before==pins
write(OUT/'inputs-before.json',before)

statements=json.loads(read(author/'source-statements.json'));checked=0
for name,module in statements.items():
    raw=read(Path(module['path']));assert sha(raw)==module['sha256']
    lines=raw.decode().splitlines()
    for decl,row in module['declarations'].items():
        s=row['statement_or_definition'];assert sha(s.encode())==row['sha256']
        assert '\n'.join(lines[row['line']-1:]).startswith(s)
        checked+=1
assert checked==346

excerpts=[]
spans={
 'rocq/AguaL.v':[(117,131),(183,187)],
 'rocq/AguaLArenaMemoFindFunction.v':[(36,48)],
 'rocq/AguaLArenaTypedNameRank.v':[(103,109)],
 'rocq/AguaLArenaNameReflag.v':[(206,208)],
 'rocq/AguaLArenaNamePromotionMemoCalls.v':[(63,81),(117,123),(151,175)],
 'rocq/AguaLArenaNamePromotionControl.v':[(40,60),(98,108)],
 'rocq/AguaLArenaPersistentStringPromotion.v':[(39,67),(88,108),(125,153)],
 'rocq/AguaLTypedNameStringInternActual.v':[(105,124)],
 'rocq/AguaLArenaNameStringPromotionPreparation.v':[(47,58)],
 'rocq/AguaLArenaNamePromotionMemoFrames.v':[(145,170)],
 'rocq/AguaLArenaTypedNamePromotionSuccess.v':[(27,46)],
 'rocq/AguaLArenaTypedNamePromotionExtension.v':[(22,31),(93,108)]}
for rel,ranges in spans.items():
    p=REPO/rel;raw=read(p);assert str(p)in pins
    ls=raw.splitlines(keepends=True)
    for a,b in ranges:
        span=b''.join(ls[a-1:b]);excerpts.append({'path':rel,'file_sha256':sha(raw),
          'first_line':a,'last_line':b,'span_sha256':sha(span),'text':span.decode()})
write(OUT/'independent-source-excerpts.json',{'schema':'name_promotion_f8_peer_source_excerpts_v1','excerpts':excerpts})

review_doc=CLOUD/'NAME_PROMOTION_ACTUAL_F8_INDEPENDENT_DESIGN_REVIEW_V1.md'
record={
 'schema':'name_promotion_actual_f8_independent_design_review_v1',
 'status':'source_design_clear_for_additive_proof_implementation_with_open_helpers',
 'candidate':{'path':str(candidate),'sha256':pins[str(candidate)]},
 'candidate_document':{'path':str(doc),'sha256':pins[str(doc)]},
 'candidate_manifest':{'path':str(author/'manifest.json'),'sha256':pins[str(author/'manifest.json')]},
 'review_document':{'path':str(review_doc),'sha256':sha(read(review_doc))},
 'candidate_input_count':53,'additional_repository_source_count':5,'total_bound_inputs':len(pins),
 'author_source_declaration_spans_verified':checked,
 'public_statement_honest':True,'blocking_statement_defects':[],
 'recursive_semantic_callback_premise':False,'guessed_endpoint_premise':False,
 'final_wellformedness_or_frame_premise':False,'temporary_eleven_WF_required':False,
 'induction':{'measure':'interpreter n','shape':'paired ordinary induction with all context variables generalized',
  'nested_events_at_k_when_n_Sk':True,'same_fuel_callback_needed':False,
  'source_word_only_decrements_outer_to_arm':True,'anonymous_zero_supported':True},
 'second_probe':{'both_hit_and_miss_required':True,'first_probe_slot_reused':False,
  'return_is_saved_arm_result_not_put_zero':True,
  'implementation_clarification':'Recover exact model equation from memo_find_invoke at the second actual find; transport across heap-preserving setLocs then use pn_put_actual. pn_find_actual drops the model equation; pn_find_put_actual cannot directly identify assigned caller locals with its raw probed state.'},
 'B1_string_frame':{'missing_from_frozen_record':True,'derivable_source_route_identified':True,
  'route':['retained PiNStrPreparation and actual bracket','reflag physical stores/slices/query without eleven-WF',
   'string_actual_typed at actual cleared call','constructor frame plus copy/clear/restore frames',
   'name_memo_physical_frame'],'proved_here':False},
 'open_implementation_obligations':['B1 all actual interner memo-frame companions',
  'B2 transparent pure arm and semantic post','B3 read/local/model-equation normalization',
  'B4 packaged physical/semantic interner context','paired actual proof and explicit corollaries',
  'new full dependency/source maps and fresh compilation/kernel/assumption audits'],
 'persistent_ops':{'historical_F7':old_map['AguaLArenaTypedNamePersistentOps'],
  'future_current':pins[str(REPO/'rocq/AguaLArenaTypedNamePersistentOps.v')],
  'historical_map_mutated':False,'future_complete_map_created':False,
  'current_repair_elaboration_inferred':False},
 'author_sources_mutated':False,'actual_proof_tool_executed':False,
 'runtime_or_prefix_or_process_read':False,'archive_or_lock_action':False,
 'execution_authorization':False,'F9_authorized':False,
 'proof_acceptance':False,'runtime_acceptance':False,'resource_acceptance':False,'full_port_complete':False}
assert record['persistent_ops']['historical_F7']=='805e7aaf0b864bbbebafe7e19dac2c90dfbd36c84af9e524b2be1891e8f785a9'
assert record['persistent_ops']['future_current']=='7c53986f3a8f471ec65aa63705cbcbf99858dfd045bfdc79306bc3c738f44349'
review=CLOUD/'name-promotion-actual-f8-independent-design-review-v1.json'
write(review,record)
after={p:sha(read(Path(p)))for p in pins};assert after==before
write(OUT/'inputs-after.json',after)
write(OUT/'metadata-checks.json',{'status':'all_finite_source_checks_passed','bound_inputs':len(pins),
 'declaration_spans':checked,'source_excerpts':len(excerpts),'all_before_after_unchanged':True,
 'only_python_metadata_checks_executed':True,'proof_acceptance':False,'full_port_complete':False})
owned=[p for p in OUT.iterdir()if p.is_file()]+[review_doc,review]
files={str(p):{'sha256':sha(read(p)),'bytes':len(read(p))}for p in sorted(owned)}
write(OUT/'manifest.json',{'schema':'name_promotion_actual_f8_peer_design_manifest_v1','files':files,
 'source_only':True,'proof_acceptance':False,'full_port_complete':False})
print(json.dumps({'review_sha256':sha(read(review)),'manifest_sha256':sha(read(OUT/'manifest.json')),
 'review_document_sha256':sha(read(review_doc)),'bound_inputs':len(pins),'declaration_spans':checked}))
