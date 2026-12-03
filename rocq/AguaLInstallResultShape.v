(** Installation arms return the literal three-word protocol. This follows
    from their executed return statements, including early-return branches. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words.
From ConLeche Require Import X64CompilerBin.
From ConLeche Require Import AguaL.
From ConLeche Require Import AguaLInstallStepGoCode.
From ConLeche Require Import AguaLInstallActions.
Import ListNotations X64Words X64CompilerBin AguaL AguaLInstallStepGoCode AguaLInstallActions.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLInstallResultShape.
Definition ReturnedShape signal:=exists accumulator pending,
 signal=Returned[accumulator;W 0;W 0]\/signal=Returned[accumulator;W 1;pending].
Local Opaque exec invoke U W eqb immediate deferred pinned.
Lemma immediate_shape p fuel name s signal final:
 step p(exec p fuel)(immediate name)s=Ok(signal,final)->ReturnedShape signal.
Proof.
 intro Run;destruct(immediate_run p fuel name s signal final Run)as[values[called[Call[Signal Final]]]].
 exists(hd(W 0)values),(W 0);left;exact Signal.
Qed.
Lemma deferred_shape p fuel name flag kind s signal final:
 step p(exec p fuel)(deferred name flag kind)s=Ok(signal,final)->ReturnedShape signal.
Proof.
 intro Run;destruct(deferred_run p fuel name flag kind s signal final Run)as[values[called[Call[Signal Final]]]].
 exists(hd(W 0)values),(hd(W 0)(tl values));right;exact Signal.
Qed.
Lemma sequence_return_shape p fuel first second s signal final:
 (forall result after,step p(exec p fuel)first s=Ok(result,after)->ReturnedShape result)->
 step p(exec p fuel)(Seq first second)s=Ok(signal,final)->ReturnedShape signal.
Proof.
 intros Shape Run;cbn[step]in Run.
 destruct(step p(exec p fuel)first s)as[[result after]|error]eqn:First;cbn[bind]in Run;[|discriminate].
 destruct(Shape result after eq_refl)as[accumulator[pending[Return|Return]]];subst result;
 cbn[bind]in Run;injection Run as Signal Final;subst signal;
 exists accumulator,pending;[left|right];reflexivity.
Qed.
Local Transparent pinned.
Theorem pinned_shape p fuel pinName checkName valueName first last flag kind s signal final:
 step p(exec p fuel)(pinned pinName checkName valueName first last flag kind)s=Ok(signal,final)->
 ReturnedShape signal.
Proof.
 intro Run;unfold pinned in Run;cbn[step evalArgs evalE bind]in Run.
 destruct(invoke p(exec p fuel)pinName[locals s 3%nat;first;last]s)
  as[[values called]|error]eqn:Call;cbn[bind]in Run;[|discriminate].
 cbn[step evalC evalCmp evalE setLocs setLoc locals hd tl Nat.eqb bind]in Run.
 destruct(eqb(hd(W 0)values)(W 0));cbn[negb bind step]in Run.
 - eapply deferred_shape;exact Run.
 - refine(sequence_return_shape p fuel(immediate checkName)(deferred valueName flag kind)
    (setLocs called[4%nat]values)signal final _ Run).
   intros result after H;exact(immediate_shape p fuel checkName(setLocs called[4%nat]values)result after H).
Qed.
Local Opaque pinned.
End AguaLInstallResultShape.
Print Assumptions AguaLInstallResultShape.pinned_shape.
