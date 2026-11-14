#!/usr/bin/env python3
"""Prove actual apply_nstr preserves the pool allocation invariant."""
import argparse,hashlib
from pathlib import Path
from grow_clear_checker import ROOT,SOURCE_SHA
TEXT = r'''(** Actual apply_nstr retains live pool intervals and PoolOK for subsequent lines. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import Syntax X64Words AguaL AguaLStage AguaLBceState
  AguaLArenaSchema AguaLArenaSchemas AguaLArenaPool AguaLArenaProtectedPool AguaLArenaNamePoolBounded
  AguaLArenaNameLevelState AguaLArenaNameMemorySyntax AguaLArenaNameSyntax AguaLArenaStringInvokePool
  AguaLArenaStringInvokeFrame AguaLFrontIdPoolBounded AguaLFrontStringCode AguaLFrontNameMeaning AguaLFrontNameTable
  AguaCheckerFrontStringApply AguaCheckerFrontDecoded AguaCheckerFrontIdEffects AguaCheckerSourceProgram
  AguaCheckerStringRead AguaCheckerStringFind AguaCheckerStringPush AguaCheckerStringIntern.
Import ListNotations X64Words AguaL AguaLStage AguaLBceState AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaPool AguaLArenaProtectedPool AguaLArenaNamePoolBounded AguaLArenaNameLevelState
  AguaLArenaNameMemorySyntax AguaLArenaNameSyntax AguaLArenaStringInvokePool AguaLArenaStringInvokeFrame
  AguaLFrontIdPoolBounded AguaLFrontStringCode AguaLFrontNameMeaning AguaLFrontNameTable.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Local Opaque U W AguaCheckerSourceProgram.
Theorem checker_apply_nstr_pool_body names levels fuel state signal final nameHandles nameValues :
  NameLevelState names levels(heap state) -> FrontNameTable(heap state)nameHandles nameValues ->
  PoolOK(heap state) -> NamePoolBounded(heap state) ->
  U(locals state 2)+U(locals state 3)<=U(poolTop(heap state)) ->
  step AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)
    (frontStringBody "name_get" "name_fresh" "intern_nstr" "name_put")state=Ok(signal,final) ->
  signal=Returned[W 0] /\ PoolOK(heap final) /\ NamePoolBounded(heap final).
Proof.
  intros Initial NameTable Pool Bounds FreshRange Run.
  cbn [frontStringBody step evalArgs evalE bind] in Run.
  destruct (invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel) "name_get" [locals state 1] state)
    as [[qvalues qs]|error] eqn:Get;cbn [bind] in Run;[|discriminate].
  destruct (checker_name_semantic_get fuel state (locals state 1) qvalues qs nameHandles nameValues NameTable Get)
    as [Same [q [parent [QV [QFits [Parent ParentMeaning]]]]]].
  subst qs qvalues;cbn [setLocs setLoc locals Nat.eqb hd tl] in Run.
  set (freshReady:=setLoc state 4 q) in *.
  destruct (invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel) "name_fresh" [locals state 0] freshReady)
    as [[fvalues fs]|error] eqn:Fresh;cbn [bind] in Run;[|discriminate].
  destruct (checker_name_semantic_fresh fuel freshReady (locals state 0) fvalues fs nameHandles nameValues NameTable Fresh)
    as [FV [Same FreshId]].
  subst fs fvalues;cbn [setLocs setLoc locals Nat.eqb hd tl] in Run.
  set (internReady:=setLoc freshReady 5 (W 0)) in *.
  cbn [freshReady setLoc locals Nat.eqb] in Run.
  destruct (invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel) "intern_nstr" [q;locals state 2;locals state 3] internReady)
    as [[ivalues ims]|error] eqn:Intern;cbn [bind] in Run;[|discriminate].
  destruct ParentMeaning as[parentFuel ParentRead].
  pose proof(name_memory_syntax_sound names(heap state)parentFuel q parent(state_names _ _ _ Initial)ParentRead)as ParentD.
  destruct(string_invoke_pool names(syntaxToName parent)AguaCheckerSourceProgram fuel "intern_nstr" "lit_hash"
    "nstr_find" "nstr_match" "limbs_eq" "nstr_push" (W 67108864)(W 2214592512)internReady q(locals state 2)(locals state 3)ivalues ims
    (state_names _ _ _ Initial)Bounds FreshRange ParentD ltac:(split;reflexivity) checker_lit_hash_lookup checker_limbs_eq_lookup
    checker_nstr_match_lookup checker_nstr_find_lookup checker_nstr_push_lookup checker_intern_nstr_lookup Intern)
    as[ILocals[value[IV AfterBounds]]].
  destruct(string_invoke_frame names(syntaxToName parent)AguaCheckerSourceProgram fuel "intern_nstr" "lit_hash"
    "nstr_find" "nstr_match" "limbs_eq" "nstr_push" (W 67108864)(W 2214592512)internReady q(locals state 2)(locals state 3)ivalues ims
    (state_names _ _ _ Initial)ParentD ltac:(split;reflexivity) checker_lit_hash_lookup checker_limbs_eq_lookup
    checker_nstr_match_lookup checker_nstr_find_lookup checker_nstr_push_lookup checker_intern_nstr_lookup Intern)
    as[_[other[Other Frame]]].
  pose proof(protected_pool_ok CStr(heap internReady)(heap ims)Frame Pool)as AfterPool.
  subst ivalues;cbn [setLocs setLoc locals Nat.eqb hd tl step evalC evalE evalArgs evalCmp bind] in Run.
  destruct (U (W 4294967296) <=? U value)%Z eqn:Bound;cbn [step evalE bind] in Run;[discriminate|].
  apply Z.leb_gt in Bound;change (U value<4294967296) in Bound.
  cbn [setLoc locals Nat.eqb] in Run.
  rewrite ILocals in Run;cbn [internReady freshReady setLoc locals Nat.eqb hd tl] in Run.
  set (putReady:=setLoc ims 6 value) in *.
  destruct (invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel) "name_put" [locals state 0;value] putReady)
    as [[pvalues ps]|error] eqn:Put;cbn [bind] in Run;[|discriminate].
  destruct(checker_front_id_frame "name_put" fuel[locals state 0;value]putReady pvalues ps
    ltac:(cbn[checkerFrontIdNames In];tauto)Put)as[PutLocals PutFrame].
  injection Run as Signal Output;subst signal final;split;[reflexivity|split].
  - eapply front_id_pool_ok;eassumption.
  - eapply front_id_pool_bounded;eassumption.
Qed.
Theorem checker_apply_nstr_pool names levels fuel state i pre o l returned final nameHandles nameValues :
  NameLevelState names levels(heap state) -> FrontNameTable(heap state)nameHandles nameValues ->
  PoolOK(heap state) -> NamePoolBounded(heap state) -> U o+U l<=U(poolTop(heap state)) ->
  invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"apply_nstr"[i;pre;o;l]state=Ok(returned,final) ->
  PoolOK(heap final) /\ NamePoolBounded(heap final).
Proof.
  intros State Names Pool Bounds Fresh Run.
  apply invoke_body with(fd:=exactFrontString "name_get" "name_fresh" "intern_nstr" "name_put")in Run;
    [|exact checker_apply_nstr_lookup].
  destruct Run as[r[last[Body[Values Output]]]];destruct fuel as[|fuel];[discriminate|].
  change(step AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)
    (frontStringBody "name_get" "name_fresh" "intern_nstr" "name_put")
    (AguaL.State(heap state)(localsInit[i;pre;o;l]))=Ok(r,last))in Body.
  destruct(checker_apply_nstr_pool_body names levels fuel(AguaL.State(heap state)(localsInit[i;pre;o;l]))r last
    nameHandles nameValues State Names Pool Bounds Fresh Body)as[Signal Post].
  subst final;exact Post.
Qed.
Print Assumptions checker_apply_nstr_pool.
'''
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 if hashlib.sha256((ROOT/'con-agua-hol-light/artifact/staged/checker.prog').read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerFrontApplyNstrPool.v').write_text(TEXT)
 print('Generated actual apply_nstr pool preservation.')
if __name__=='__main__':main()
