(** Source-only follow-up. Classify the actual dispatch and pin result, then
    compose its selected invocation with the concrete installed-record proof.
    No abstract callee-success or callee-correctness predicate is assumed. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words.
From ConLeche Require Import AguaL.
From ConLeche Require Import AguaLErecAllocMeaning.
From ConLeche Require Import AguaLErecInitializedPool.
From ConLeche Require Import AguaLInstallStepGoCode.
From ConLeche Require Import AguaLInstallSelectedCall.
From ConLeche Require Import AguaLInstallResultShape.
From ConLeche Require Import AguaLConcreteInstallValueRecords.
From ConLeche Require Import AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLErecAllocMeaning AguaLErecInitializedPool
 AguaLInstallStepGoCode AguaLInstallSelectedCall AguaLInstallResultShape AguaLConcreteInstallValueRecords.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLInstallDispatchRecords.
Local Opaque AguaCheckerSourceProgram exec invoke U W pinned immediate deferred.
Definition Chosen p fuel (pinName:string) checkName valueName s signal final:=
 exists start ciKind vgKind defer,
 PoolSmall(heap start)/\locals start 0%nat=locals s 0%nat/\locals start 1%nat=locals s 1%nat/\
 SelectedCall p fuel checkName valueName ciKind vgKind defer start signal final.
Lemma pinned_chosen p fuel pinName checkName valueName first last ciKind vgKind s signal final:
 PoolSmall(heap s)->
 step p(exec p fuel)(pinned pinName checkName valueName first last ciKind vgKind)s=Ok(signal,final)->
 Chosen p fuel pinName checkName valueName s signal final.
Proof.
 intros Small Run.
 destruct(pinned_execution p fuel pinName checkName valueName first last ciKind vgKind s signal final Run)
  as[pinValues[called[Pin Action]]].
 pose proof(call_pool p fuel pinName[locals s 3%nat;first;last]s pinValues called Pin Small)as CalledSmall.
 pose proof(@ConLeche.AguaLStage.AguaLStage.invoke_locals p(exec p fuel)pinName[locals s 3%nat;first;last]s pinValues called Pin)as Locals.
 exists(setLocs called[4%nat]pinValues),ciKind,vgKind,(X64Words.eqb(hd(W 0)pinValues)(W 0)).
 split;[exact CalledSmall|split;[|split]].
 - cbn[setLocs setLoc locals hd tl Nat.eqb];rewrite Locals;reflexivity.
 - cbn[setLocs setLoc locals hd tl Nat.eqb];rewrite Locals;reflexivity.
 - apply selected_call;exact Action.
Qed.
Lemma action_chosen p fuel pinName checkName valueName ciKind vgKind (defer:bool) s signal final:
 PoolSmall(heap s)->
 (if defer then step p(exec p fuel)(deferred valueName ciKind vgKind)s=Ok(signal,final)
  else step p(exec p fuel)(immediate checkName)s=Ok(signal,final))->
 Chosen p fuel pinName checkName valueName s signal final.
Proof.
 intros Small Action;exists s,ciKind,vgKind,defer.
 split;[exact Small|split;[reflexivity|split;[reflexivity|apply selected_call;exact Action]]].
Qed.
Theorem choose p fuel pinName checkName valueName s signal final:
 PoolSmall(heap s)->
 step p(exec p fuel)(dispatch pinName checkName valueName)s=Ok(signal,final)->
 Chosen p fuel pinName checkName valueName s signal final.
Proof.
 intros Small Run;unfold dispatch in Run.
 destruct(X64Words.eqb(locals s 2%nat)(W 2))eqn:Two.
 - erewrite guarded_true in Run.
   + eapply pinned_chosen;[exact Small|exact Run].
   + cbn[evalC evalE evalCmp bind];rewrite Two;reflexivity.
   + intros;eapply pinned_shape;eassumption.
 - erewrite guarded_false in Run;[|cbn[evalC evalE evalCmp bind];rewrite Two;reflexivity].
   destruct(X64Words.eqb(locals s 2%nat)(W 3))eqn:Three.
   + erewrite guarded_true in Run.
     * exact(action_chosen p fuel pinName checkName valueName(W 2)(W 1)true s signal final Small Run).
     * cbn[evalC evalE evalCmp bind];rewrite Three;reflexivity.
     * intros;eapply deferred_shape;eassumption.
   + erewrite guarded_false in Run;[|cbn[evalC evalE evalCmp bind];rewrite Three;reflexivity].
     destruct(X64Words.eqb(locals s 2%nat)(W 4))eqn:Four.
     * erewrite guarded_true in Run.
       -- eapply pinned_chosen;[exact Small|exact Run].
       -- cbn[evalC evalE evalCmp bind];rewrite Four;reflexivity.
       -- intros;eapply pinned_shape;eassumption.
     * erewrite guarded_false in Run;[|cbn[evalC evalE evalCmp bind];rewrite Four;reflexivity].
       exact(action_chosen p fuel pinName checkName valueName(W 0)(W 0)false s signal final Small Run).
Qed.
Definition ReturnRecords fuel index view values memory:=
 (exists start returned called,
  invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"check_decl"
   [index;view]start=Ok(returned,called)/\
  values=[hd(W 0)returned;W 0;W 0]/\memory=heap called)\/
 (exists start ciKind vgKind newView groupBase called,
  invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"install_value"
   [index;view;ciKind;vgKind]start=Ok([newView;groupBase],called)/\
  values=[newView;W 1;groupBase]/\memory=heap called/\
  Records(heap start)memory index ciKind vgKind newView groupBase).
Theorem execution fuel s signal final:
 PoolSmall(heap s)->
 step AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)
  (dispatch "pin_in" "check_decl" "install_value")s=Ok(signal,final)->
 ReturnRecords fuel(locals s 0%nat)(locals s 1%nat)(retVal signal)(heap final).
Proof.
 intros Small Run.
 destruct(choose AguaCheckerSourceProgram fuel "pin_in" "check_decl" "install_value"s signal final Small Run)
  as(start & ciKind & vgKind & defer & StartSmall & Index & View & Selected).
 unfold SelectedCall in Selected;destruct defer.
 - destruct Selected as[returned[called[Call[Signal Final]]]].
   rewrite Index,View in Call.
   destruct(AguaLConcreteInstallValueRecords.pool fuel(locals s 0%nat)(locals s 1%nat)
    ciKind vgKind start returned called StartSmall Call)as[newView[groupBase[Returned Record]]].
   right;exists start,ciKind,vgKind,newView,groupBase,called.
   split;[rewrite <-Returned;exact Call|split;[rewrite Signal,Returned;reflexivity|split]].
   + rewrite Final;reflexivity.
   + rewrite Final;exact Record.
 - destruct Selected as[returned[called[Call[Signal Final]]]].
   left;exists start,returned,called;split;[rewrite <-Index,<-View;exact Call|split].
   + rewrite Signal;reflexivity.
   + rewrite Final;reflexivity.
Qed.
End AguaLInstallDispatchRecords.
Print Assumptions AguaLInstallDispatchRecords.execution.
