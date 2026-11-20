(** Arbitrarily many source get/modify calls preserve the reference protocol
    and have a sequential history at their actual release points. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import SourceRefProtocol.
Import ListNotations.
Unset Implicit Arguments.
Module SourceRefHistory.
Import SourceRefProtocol.
Inductive Request:=Get|ModifyGet(f:nat->nat*nat).
Definition waiting op:=match op with Get=>WaitingGet|ModifyGet f=>WaitingModify f end.
Definition invoke w op s:=match threads s w with
 |Idle|Returned _=>Some(update s w(waiting op))|_=>None end.
Lemma quiet value s w p:Good value s->owned(threads s w)=None->owned p=None->Good value(update s w p).
Proof.
 intros Valid Before After;unfold Good,update in *;cbn[cell threads].
 destruct(cell s)as[v|].
 - destruct Valid as[Equal Empty];split;[exact Equal|intro j;destruct(Nat.eq_dec j w)as[->|Different];
   [rewrite same;exact After|rewrite other by exact Different;apply Empty]].
 - destruct Valid as[i[Own Others]].
   assert(Different:i<>w)by(intro Equal;subst i;rewrite Before in Own;discriminate).
   exists i;split;[rewrite other by exact Different;exact Own|].
   intros j NotOwner;destruct(Nat.eq_dec j w)as[->|NotWriter];
   [rewrite same;exact After|rewrite other by exact NotWriter;apply Others;exact NotOwner].
Qed.
Theorem invoke_valid value s w op out:Good value s->invoke w op s=Some out->Good value out.
Proof.
 intros Valid Run;unfold invoke in Run;destruct(threads s w)eqn:Phase;try discriminate;
 inversion Run;subst out;apply quiet;try exact Valid;[rewrite Phase;reflexivity|destruct op;reflexivity|
 rewrite Phase;reflexivity|destruct op;reflexivity].
Qed.
Inductive Step:State->Event->State->Prop:=
 |call:forall s w op out,invoke w op s=Some out->Step s Silent out
 |advance:forall s w out event,tick w s=Some(out,event)->Step s event out.
Inductive Runs:State->list Event->State->Prop:=
 |refl:forall s,Runs s[]s
 |more:forall s event mid events out,Step s event mid->Runs mid events out->Runs s(event::events)out.
Fixpoint observations value events:=match events with
 |[]=>Some value|event::rest=>match observe value event with None=>None|Some next=>observations next rest end end.
Theorem step_refinement value s event out:Step s event out->Good value s->
 exists next,observe value event=Some next /\ Good next out.
Proof.
 intro Step;destruct Step;intro Valid.
 - exists value;split;[reflexivity|eapply invoke_valid;eauto].
 - eapply SourceRefProtocol.refinement;eauto.
Qed.
Theorem trace value s events out:Runs s events out->Good value s->
 exists next,observations value events=Some next /\ Good next out.
Proof.
 intro Run;revert value;induction Run;intros value Valid.
 - exists value;split;[reflexivity|exact Valid].
 - destruct(step_refinement value s event mid H Valid)as[v[Observed GoodMid]].
   destruct(IHRun v GoodMid)as[last[Rest GoodOut]].
   exists last;split;[cbn[observations];rewrite Observed;exact Rest|exact GoodOut].
Qed.
Theorem initialized value events out:Runs(initial value)events out->
 exists next,observations value events=Some next /\ Good next out.
Proof. intro Run;eapply trace;[exact Run|apply initial_good]. Qed.
Definition claim:=ModifyGet(fun n=>(n,S n)).
Definition lower k:=ModifyGet(fun n=>(0,Nat.min n k)).
Theorem claim_return value s w held:Good value s->threads s w=HeldModify(fun n=>(n,S n))held->
 exists out,tick w s=Some(out,Modify w value value(S value)) /\ Good(S value)out.
Proof.
 intros Valid Thread;assert(Own:owned(threads s w)=Some held)by(rewrite Thread;reflexivity).
 destruct(owner value s w held Valid Own)as[_[Equal _]];subst held.
 exists(mkState(Some(S value))(replace(threads s)w(Returned value)));split.
 - unfold tick;rewrite Thread;reflexivity.
 - eapply release;[exact Valid|exact Own|reflexivity].
Qed.
Theorem lower_return value s w held k:Good value s->threads s w=HeldModify(fun n=>(0,Nat.min n k))held->
 exists out,tick w s=Some(out,Modify w value 0(Nat.min value k)) /\ Good(Nat.min value k)out.
Proof.
 intros Valid Thread;assert(Own:owned(threads s w)=Some held)by(rewrite Thread;reflexivity).
 destruct(owner value s w held Valid Own)as[_[Equal _]];subst held.
 exists(mkState(Some(Nat.min value k))(replace(threads s)w(Returned 0)));split.
 - unfold tick;rewrite Thread;reflexivity.
 - eapply release;[exact Valid|exact Own|reflexivity].
Qed.
End SourceRefHistory.
Print Assumptions SourceRefHistory.initialized.
Print Assumptions SourceRefHistory.claim_return.
Print Assumptions SourceRefHistory.lower_return.
