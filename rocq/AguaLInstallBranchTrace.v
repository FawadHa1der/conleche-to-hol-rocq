(** Source-only later bridge, excluded from the frozen eight record-return
    firstchecks. Retain exact tag/kind and pin-call provenance so a later
    denotation theorem can relate the selected memory to the entry memory.
    In particular, no equality of their semantic decoders is assumed. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words.
From ConLeche Require Import AguaL.
From ConLeche Require Import AguaLStage.
From ConLeche Require Import AguaLErecAllocMeaning.
From ConLeche Require Import AguaLErecInitializedPool.
From ConLeche Require Import AguaLInstallStepGoCode.
From ConLeche Require Import AguaLInstallResultShape.
From ConLeche Require Import AguaLInstallSelectedCall.
Import ListNotations X64Words AguaL AguaLStage AguaLErecAllocMeaning AguaLErecInitializedPool
 AguaLInstallStepGoCode AguaLInstallResultShape AguaLInstallSelectedCall.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLInstallBranchTrace.
Inductive Branch p fuel pinName (s:state):state->word->word->bool->Prop:=
| definition_pin pinValues called:
 X64Words.eqb(locals s 2%nat)(W 2)=true->
 invoke p(exec p fuel)pinName[locals s 3%nat;W 15;W 30]s=Ok(pinValues,called)->
 Branch p fuel pinName s(setLocs called[4%nat]pinValues)(W 1)(W 0)
  (X64Words.eqb(hd(W 0)pinValues)(W 0))
| theorem_direct:
 X64Words.eqb(locals s 2%nat)(W 2)=false->X64Words.eqb(locals s 2%nat)(W 3)=true->
 Branch p fuel pinName s s(W 2)(W 1)true
| opaque_pin pinValues called:
 X64Words.eqb(locals s 2%nat)(W 2)=false->X64Words.eqb(locals s 2%nat)(W 3)=false->
 X64Words.eqb(locals s 2%nat)(W 4)=true->
 invoke p(exec p fuel)pinName[locals s 3%nat;W 44;W 46]s=Ok(pinValues,called)->
 Branch p fuel pinName s(setLocs called[4%nat]pinValues)(W 0)(W 2)
  (X64Words.eqb(hd(W 0)pinValues)(W 0))
| other_immediate:
 X64Words.eqb(locals s 2%nat)(W 2)=false->X64Words.eqb(locals s 2%nat)(W 3)=false->
 X64Words.eqb(locals s 2%nat)(W 4)=false->
 Branch p fuel pinName s s(W 0)(W 0)false.
Local Opaque U W invoke exec pinned immediate deferred.
Theorem execution p fuel pinName checkName valueName s signal final:
 step p(exec p fuel)(dispatch pinName checkName valueName)s=Ok(signal,final)->
 exists start ciKind vgKind defer,
 Branch p fuel pinName s start ciKind vgKind defer/\
 SelectedCall p fuel checkName valueName ciKind vgKind defer start signal final.
Proof.
 intro Run;unfold dispatch in Run.
 destruct(X64Words.eqb(locals s 2%nat)(W 2))eqn:Two.
 - erewrite guarded_true in Run.
   + destruct(pinned_execution p fuel pinName checkName valueName(W 15)(W 30)(W 1)(W 0)s signal final Run)
      as[pinValues[called[Pin Action]]].
     exists(setLocs called[4%nat]pinValues),(W 1),(W 0),(X64Words.eqb(hd(W 0)pinValues)(W 0)).
     split;[apply definition_pin;assumption|apply selected_call;exact Action].
   + cbn[evalC evalE evalCmp bind];rewrite Two;reflexivity.
   + intros;eapply pinned_shape;eassumption.
 - erewrite guarded_false in Run;[|cbn[evalC evalE evalCmp bind];rewrite Two;reflexivity].
   destruct(X64Words.eqb(locals s 2%nat)(W 3))eqn:Three.
   + erewrite guarded_true in Run.
     * exists s,(W 2),(W 1),true;split;[apply theorem_direct;assumption|].
       apply selected_call;exact Run.
     * cbn[evalC evalE evalCmp bind];rewrite Three;reflexivity.
     * intros;eapply deferred_shape;eassumption.
   + erewrite guarded_false in Run;[|cbn[evalC evalE evalCmp bind];rewrite Three;reflexivity].
     destruct(X64Words.eqb(locals s 2%nat)(W 4))eqn:Four.
     * erewrite guarded_true in Run.
       -- destruct(pinned_execution p fuel pinName checkName valueName(W 44)(W 46)(W 0)(W 2)s signal final Run)
           as[pinValues[called[Pin Action]]].
          exists(setLocs called[4%nat]pinValues),(W 0),(W 2),(X64Words.eqb(hd(W 0)pinValues)(W 0)).
          split;[apply opaque_pin;assumption|apply selected_call;exact Action].
       -- cbn[evalC evalE evalCmp bind];rewrite Four;reflexivity.
       -- intros;eapply pinned_shape;eassumption.
     * erewrite guarded_false in Run;[|cbn[evalC evalE evalCmp bind];rewrite Four;reflexivity].
       exists s,(W 0),(W 0),false;split;[apply other_immediate;assumption|].
       apply selected_call;exact Run.
Qed.
Theorem branch_arguments p fuel pinName s start ciKind vgKind defer:
 Branch p fuel pinName s start ciKind vgKind defer->
 locals start 0%nat=locals s 0%nat/\locals start 1%nat=locals s 1%nat.
Proof.
 intro Trace;destruct Trace;try(split;reflexivity).
 all:match goal with
 |Call:invoke ?program(exec ?program ?budget)?pin ?arguments ?entry=Ok(?values,?called)|-_=>
  pose proof(@invoke_locals program(exec program budget)pin arguments entry values called Call)as Locals
 end.
 all:split;cbn[setLocs setLoc locals hd tl Nat.eqb];rewrite Locals;reflexivity.
Qed.
Theorem branch_pool p fuel pinName s start ciKind vgKind defer:
 Branch p fuel pinName s start ciKind vgKind defer->
 PoolSmall(heap s)->PoolSmall(heap start).
Proof.
 intros Trace Small;destruct Trace;try exact Small.
 all:match goal with
 |Call:invoke ?program(exec ?program ?budget)?pin ?arguments ?entry=Ok(?values,?called)|-_=>
  exact(call_pool program budget pin arguments entry values called Call Small)
 end.
Qed.
End AguaLInstallBranchTrace.
Print Assumptions AguaLInstallBranchTrace.execution.
