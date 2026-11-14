(** Source GroupChecked and proof-carrying record replies, constructed by the
    actual fresh-state pending check. Erasure is the existing worker value. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax CachedState CachedPending.
Import ListNotations.
Unset Implicit Arguments.
Module CachedRecordEvidence.
Local Opaque CachedPending.fresh CachedPending.check.
Definition GroupChecked mode fe pcs k:Prop:=match nth_error pcs k with
 |Some pc=>CachedPending.fresh mode fe pc=inr tt|None=>True end.
Definition Result mode fe pcs:Type:=(CachedPending.Failure+{k:nat|GroupChecked mode fe pcs k})%type.
Definition erase mode fe pcs(r:Result mode fe pcs):CachedPending.Result nat:=match r with
 |inl err=>inl err|inr k=>inr(proj1_sig k)end.
Theorem group_run mode fe pcs k pc:nth_error pcs k=Some pc->
 (GroupChecked mode fe pcs k<->exists out,CachedPending.check mode fe pc CachedState.empty=inr(tt,out)).
Proof. intro Found;unfold GroupChecked;rewrite Found;apply CachedPending.fresh_success. Qed.
Definition computed mode fe pcs k pc(Found:nth_error pcs k=Some pc):
 {r:Result mode fe pcs|erase mode fe pcs r=CachedPending.worker mode fe k pc}.
Proof.
 unfold CachedPending.worker.
 destruct(CachedPending.fresh mode fe pc)as[err|[]]eqn:Checked.
 - exact(exist _(inl err)eq_refl).
 - assert(Good:GroupChecked mode fe pcs k)by(unfold GroupChecked;rewrite Found;exact Checked).
   exact(exist _(inr(exist _ k Good))eq_refl).
Defined.
Definition worker mode fe pcs k pc Found:=proj1_sig(computed mode fe pcs k pc Found).
Theorem worker_value mode fe pcs k pc Found:erase mode fe pcs(worker mode fe pcs k pc Found)=CachedPending.worker mode fe k pc.
Proof. exact(proj2_sig(computed mode fe pcs k pc Found)). Qed.
Theorem all_records mode fe pcs:(forall k,GroupChecked mode fe pcs k)<->
 Forall(fun pc=>CachedPending.fresh mode fe pc=inr tt)pcs.
Proof.
 split.
 - intro All;apply Forall_forall;intros pc Member;apply In_nth_error in Member as[k Found].
   specialize(All k);unfold GroupChecked in All;rewrite Found in All;exact All.
 - intros All k;unfold GroupChecked;destruct(nth_error pcs k)as[pc|]eqn:Found;[|exact I].
   apply Forall_forall with(x:=pc)in All;[exact All|apply nth_error_In with(n:=k);exact Found].
Qed.
End CachedRecordEvidence.
Print Assumptions CachedRecordEvidence.worker_value.
Print Assumptions CachedRecordEvidence.all_records.
