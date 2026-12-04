#!/usr/bin/env python3
"""Anchored text/control audit only; not elaboration or formal upstream refinement."""
from pathlib import Path
import hashlib
import re

ROOT = Path(__file__).resolve().parents[3]
UPSTREAM = Path('/workspace/upstream-con-agua/vendor/con-ron/ConRon/Arena/Promote.lean')
MODEL = ROOT / 'rocq/AguaLArenaTypedNamePromotionChecked.v'


def sha(path):
 return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def compact(text):
 return re.sub(r'\s+', '', text)


def audit():
 upstream=UPSTREAM.read_text(); source=MODEL.read_text()
 begin=upstream.index('def promoteN (m : PMemo) : Nat → NIdx → AM (PMemo × NIdx)')
 end=upstream.index('/-- con-leche:',begin)
 original=upstream[begin:end]
 start=source.index('Fixpoint nPromoteChecked ')
 stop=source.index('\n end.',start)+len('\n end.')
 model=source[start:stop]
 finishstart=source.index('Definition nPromoteFinish ')
 finishend=source.index('\n\nFixpoint',finishstart)
 finish=source[finishstart:finishend]
 markers=['|O=>None','|Datatypes.S rest=>','if persistent h then Some(memo,h,st) else',
          'match memo h with','|Some result=>Some(memo,result,st)','|None=>match nStoreView st h with',
          '|None=>None','|Some NAnonymous=>nPromoteFinish hashes memo st h NAnonymous',
          '|Some(NString parent payload)=>','|Some(NNumber parent number)=>']
 positions=[model.index(marker)for marker in markers]
 assert positions==sorted(positions)
 child='nPromoteChecked hashes rest memo st parent'
 assert model.count(child)==2
 assert model.count('nPromoteChecked')==3
 assert 'nPromoteFinish hashes nextMemo middle h(NString promoted payload)' in model
 assert 'nPromoteFinish hashes nextMemo middle h(NNumber promoted number)' in model
 assert compact(finish)==compact('''Definition nPromoteFinish hashes memo st original view
 : option(NamePromotionMemo*handle NameKind*NStore) :=
 match nPersistentInternChecked hashes st view with
 |Some(result,after)=>Some(namePromotionMemoBind memo original result,result,after)
 |None=>None end.''')
 upstreammarkers=['| 0, _ => fail (.internal "fuel exhausted: promoteN")','| fuel + 1, h => do',
  'if h.isPersistent then pure (m, h)','match m.nM[h]? with','| some r => pure (m, r)',
  'match ← viewN h with','| .anonymous => do pure (m, ← internPersistentN .anonymous)',
  '| .str p s => do','| .num p n => do','pure ({ m with nM := m.nM.insert h r }, r)']
 originalpositions=[original.index(marker)for marker in upstreammarkers]
 assert originalpositions==sorted(originalpositions)
 assert original.count('let (m, p) ← promoteN m fuel p')==2
 assert 'pure (m, ← internPersistentN (.str p s))' in original
 assert 'pure (m, ← internPersistentN (.num p n))' in original
 pairs=[
  ('fuel_zero_before_persistent',upstreammarkers[0],markers[0]),
  ('persistent_identity',upstreammarkers[2],markers[2]),
  ('scratch_memo_hit_before_view',upstreammarkers[4],markers[4]),
  ('anonymous_no_child_recursion',upstreammarkers[6],markers[7]),
  ('string_parent_predecessor_then_rebuild','let (m, p) ← promoteN m fuel p; internPersistentN (.str p s)',
   child+'; nPromoteFinish hashes nextMemo middle h(NString promoted payload)'),
  ('number_parent_predecessor_then_rebuild','let (m, p) ← promoteN m fuel p; internPersistentN (.num p n)',
   child+'; nPromoteFinish hashes nextMemo middle h(NNumber promoted number)'),
  ('override_original_key_in_returned_memo',upstreammarkers[-1],
   'Some(namePromotionMemoBind memo original result,result,after)')]
 return {'schema':'name_promotion_recursion_f6_anchored_source_audit_v1',
  'upstream':{'path':str(UPSTREAM),'sha256':sha(UPSTREAM),'first_line':upstream[:begin].count('\n')+1,
   'text':original,'text_sha256':hashlib.sha256(original.encode()).hexdigest()},
  'model':{'path':str(MODEL),'sha256':sha(MODEL),'text':model,'text_sha256':hashlib.sha256(model.encode()).hexdigest()},
  'checked_finish':{'text':finish,'text_sha256':hashlib.sha256(finish.encode()).hexdigest()},
  'branch_correspondence':[{'case':name,'upstream':up,'typed':typed}for name,up,typed in pairs],
  'ordered_model_markers':markers,'ordered_upstream_markers':upstreammarkers,
  'exact_child_calls':2,'anonymous_child_calls':0,
  'representation_boundary':'Name-component projection only: fixed-width typed handle keys, exact Nat number payload, established UTF8-byte name payload, concrete persistent checked interning and pointwise overriding memo. Option forgets source error identity; other PMemo/AState fields are outside this model.',
  'semantic_proof_boundary':'Main theorem derives child live/persistent/canonical result by fuel induction from initial eleven-clause WF, overlays, memo soundness and live input. Existential ranks and old-live transports are conclusions. No physical execution, capacities sufficient for totality, fuel/runtime equivalence, clear or reset claimed.',
  'formal_upstream_correspondence_or_proof_acceptance':False,
  'compiler_coqdep_kernel_hol_native_or_runtime_used':False,'full_port_complete':False}

if __name__=='__main__':
 import json
 a=audit()
 print(json.dumps({'branch_cases':len(a['branch_correspondence']),'child_calls':a['exact_child_calls'],
  'upstream_sha256':a['upstream']['sha256'],'model_sha256':a['model']['sha256'],
  'source_only':True,'full_port_complete':False},indent=2))
