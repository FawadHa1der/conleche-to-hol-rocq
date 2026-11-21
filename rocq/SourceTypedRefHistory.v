(** Arbitrarily many source get/modify calls preserve the reference protocol
    and have a sequential history at their actual release points. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import SourceTypedRefProtocol.
Import ListNotations.
Unset Implicit Arguments.
Module SourceTypedRefHistory.
Import SourceTypedRefProtocol.
Section Values.
Context(V R:Type).
Inductive Request:=Get|ModifyGet(f:V->R*V)|Swap(value:V).
Definition waiting(op:Request):Phase V R:=match op with
 |Get=>WaitingGet|ModifyGet f=>WaitingModify f|Swap value=>WaitingSwap value end.
Definition invoke w op(s:State V R):=match threads s w with
 |Idle|Returned _=>Some(update s w(waiting op))|_=>None end.
Lemma quiet(value:V)(s:State V R)w(p:Phase V R):Good value s->owned(threads s w)=None->owned p=None->Good value(update s w p).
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
Theorem invoke_valid(value:V)(s:State V R)w op out:Good value s->invoke w op s=Some out->Good value out.
Proof.
 intros Valid Run;unfold invoke in Run;destruct(threads s w)eqn:Phase;try discriminate;
 inversion Run;subst out;apply quiet;try exact Valid;[rewrite Phase;reflexivity|destruct op;reflexivity|
 rewrite Phase;reflexivity|destruct op;reflexivity].
Qed.
Inductive Step:State V R->Event V R->State V R->Prop:=
 |call:forall s w op out,invoke w op s=Some out->Step s Silent out
 |advance:forall s w out event,tick w s=Some(out,event)->Step s event out.
Inductive Runs:State V R->list(Event V R)->State V R->Prop:=
 |refl:forall s,Runs s[]s
 |more:forall s event mid events out,Step s event mid->Runs mid events out->Runs s(event::events)out.
Inductive Observations:V->list(Event V R)->V->Prop:=
 |observations_refl:forall v,Observations v[]v
 |observations_more:forall v event mid events out,Observe v event mid->
   Observations mid events out->Observations v(event::events)out.
Theorem step_refinement value s event out:Step s event out->Good value s->
 exists next,Observe value event next /\ Good next out.
Proof.
 intro Step;destruct Step;intro Valid.
 - exists value;split;[reflexivity|eapply invoke_valid;eauto].
 - eapply SourceTypedRefProtocol.refinement;eauto.
Qed.
Theorem trace value s events out:Runs s events out->Good value s->
 exists next,Observations value events next /\ Good next out.
Proof.
 intro Run;revert value;induction Run;intros value Valid.
 - exists value;split;[constructor|exact Valid].
 - destruct(step_refinement value s event mid H Valid)as[v[Observed GoodMid]].
   destruct(IHRun v GoodMid)as[last[Rest GoodOut]].
   exists last;split;[eapply observations_more;[exact Observed|exact Rest]|exact GoodOut].
Qed.
Theorem initialized value events out:Runs(initial value)events out->
 exists next,Observations value events next /\ Good next out.
Proof. intro Run;eapply trace;[exact Run|apply initial_good]. Qed.
Theorem modify_return value(s:State V R)w held(f:V->R*V):
 Good value s->threads s w=HeldModify f held->
 exists out,tick w s=Some(out,Modify w value(fst(f value))(snd(f value))) /\
 Good(snd(f value))out.
Proof.
 intros Valid Thread;assert(Own:owned(threads s w)=Some held)by(rewrite Thread;reflexivity).
 destruct(owner V R value s w held Valid Own)as[_[Equal _]];subst held.
 exists(mkState(Some(snd(f value)))(replace(threads s)w(Returned(inr(fst(f value))))));split.
 - unfold tick;rewrite Thread;reflexivity.
 - eapply release;[exact Valid|exact Own|reflexivity].
Qed.
End Values.
Arguments Get {V R}.
Arguments ModifyGet {V R} _.
Arguments Swap {V R} _.
End SourceTypedRefHistory.
Print Assumptions SourceTypedRefHistory.initialized.
Print Assumptions SourceTypedRefHistory.modify_return.
