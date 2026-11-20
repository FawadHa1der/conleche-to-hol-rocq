(** Source worker call identities are local; reference steps leave every
    other worker's protocol phase unchanged. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool.
From ConLeche Require Import SourceDiagnosticPoolReferences SourceRefProtocol SourceRefHistory SourceRefCalls ExportRoundsSet.
Import ListNotations.
Unset Implicit Arguments.
Module SourceDiagnosticPoolReferenceFrames.
Import SourceDiagnosticPoolReferences.
Lemma initial_good count n:Good(initial count n).
Proof.
 split;[apply R.initial_good|split;[apply R.initial_good|]].
 intros w t At;cbn[initial workers]in At;apply nth_error_In in At;apply repeat_spec in At;subst t.
 split;[left;reflexivity|split;[left;reflexivity|exact I]].
Qed.
Lemma quiet_invoke w op s:Quiet(R.threads s w)->exists out,H.invoke w op s=Some out.
Proof.
 intros[Idle|[v Returned]];unfold H.invoke;[rewrite Idle|rewrite Returned];eexists;reflexivity.
Qed.
Lemma linked_transport s out w t:R.threads(nextRef out)w=R.threads(nextRef s)w->
 R.threads(limitRef out)w=R.threads(limitRef s)w->Linked s w t->Linked out w t.
Proof. intros Next Limit Link;unfold Linked;rewrite Next,Limit;exact Link. Qed.
Lemma set_links s c l nr lr w next:
 (forall j,j<>w->R.threads nr j=R.threads(nextRef s)j /\ R.threads lr j=R.threads(limitRef s)j)->
 (forall j t,nth_error(workers s)j=Some t->Linked s j t)->
 Linked(mkState c l nr lr(ExportRoundsSet.set Worker(workers s)w next))w next->
 forall j t,nth_error(ExportRoundsSet.set Worker(workers s)w next)j=Some t->
 Linked(mkState c l nr lr(ExportRoundsSet.set Worker(workers s)w next))j t.
Proof.
 intros Frame All New j t At;rewrite ExportRoundsSet.lookup in At.
 destruct(j=?w)eqn:Equal.
 - apply Nat.eqb_eq in Equal;subst j;destruct(w<?length(workers s));[|discriminate].
   inversion At;subst t;exact New.
 - apply Nat.eqb_neq in Equal;destruct(Frame j Equal)as[Next Limit].
   eapply linked_transport;[exact Next|exact Limit|apply All;exact At].
Qed.
Lemma pure_update s w next:Good s->
 (forall old,nth_error(workers s)w=Some old->Linked s w old->Linked(update s w next)w next)->
 (exists old,nth_error(workers s)w=Some old)->Good(update s w next).
Proof.
 intros[Next[Limit All]]Local[old At];split;[exact Next|split;[exact Limit|]].
 apply set_links;[intros;split;reflexivity|exact All|apply(Local old At),All;exact At].
Qed.
Lemma invoke_next s w op ref next:Good s->H.invoke w op(nextRef s)=Some ref->
 Linked(withNext s ref R.Silent(ExportRoundsSet.set Worker(workers s)w next))w next->
 Good(withNext s ref R.Silent(ExportRoundsSet.set Worker(workers s)w next)).
Proof.
 intros[Next[Limit All]]Run New;split;[eapply H.invoke_valid;[exact Next|exact Run]|split;[exact Limit|]].
 apply set_links;[|exact All|exact New].
 intros j Different;split;[eapply C.invoke_frame;[exact Run|exact Different]|reflexivity].
Qed.
Lemma invoke_limit s w op ref next:Good s->H.invoke w op(limitRef s)=Some ref->
 Linked(withLimit s ref R.Silent(ExportRoundsSet.set Worker(workers s)w next))w next->
 Good(withLimit s ref R.Silent(ExportRoundsSet.set Worker(workers s)w next)).
Proof.
 intros[Next[Limit All]]Run New;split;[exact Next|split;[eapply H.invoke_valid;[exact Limit|exact Run]|]].
 apply set_links;[|exact All|exact New].
 intros j Different;split;[reflexivity|eapply C.invoke_frame;[exact Run|exact Different]].
Qed.
Lemma pure_good s w next:Good s->Linked(update s w next)w next->Good(update s w next).
Proof.
 intros[Next[Limit All]]New;split;[exact Next|split;[exact Limit|]].
 apply set_links;[intros;split;reflexivity|exact All|exact New].
Qed.
Lemma advance_next s w ref event next:Good s->R.tick w(nextRef s)=Some(ref,event)->
 R.Good(after(cursorShadow s)event)ref->
 Linked(withNext s ref event(ExportRoundsSet.set Worker(workers s)w next))w next->
 Good(withNext s ref event(ExportRoundsSet.set Worker(workers s)w next)).
Proof.
 intros[Next[Limit All]]Run RefGood New;split;[exact RefGood|split;[exact Limit|]].
 apply set_links;[|exact All|exact New].
 intros j Different;split;[eapply C.tick_frame;[exact Run|exact Different]|reflexivity].
Qed.
Lemma advance_limit s w ref event next:Good s->R.tick w(limitRef s)=Some(ref,event)->
 R.Good(after(limitShadow s)event)ref->
 Linked(withLimit s ref event(ExportRoundsSet.set Worker(workers s)w next))w next->
 Good(withLimit s ref event(ExportRoundsSet.set Worker(workers s)w next)).
Proof.
 intros[Next[Limit All]]Run RefGood New;split;[exact Next|split;[exact RefGood|]].
 apply set_links;[|exact All|exact New].
 intros j Different;split;[reflexivity|eapply C.tick_frame;[exact Run|exact Different]].
Qed.
Lemma set_same A(ts:list A):forall w old,nth_error ts w=Some old->ExportRoundsSet.set A ts w old=ts.
Proof.
 induction ts as[|t ts IH];intros[|w]old At;try discriminate.
 - cbn[nth_error]in At;injection At;intro;subst;reflexivity.
 - cbn[nth_error]in At;cbn[ExportRoundsSet.set];f_equal;eapply IH;exact At.
Qed.
Lemma silent_next s w ref old:Good s->R.tick w(nextRef s)=Some(ref,R.Silent)->
 R.Good(cursorShadow s)ref->nth_error(workers s)w=Some old->
 Linked(withNext s ref R.Silent(workers s))w old->Good(withNext s ref R.Silent(workers s)).
Proof.
 intros Valid Run RefGood At Link;rewrite<-(set_same _ _ w old At).
 apply advance_next;[exact Valid|exact Run|exact RefGood|rewrite set_same by exact At;exact Link].
Qed.
Lemma silent_limit s w ref old:Good s->R.tick w(limitRef s)=Some(ref,R.Silent)->
 R.Good(limitShadow s)ref->nth_error(workers s)w=Some old->
 Linked(withLimit s ref R.Silent(workers s))w old->Good(withLimit s ref R.Silent(workers s)).
Proof.
 intros Valid Run RefGood At Link;rewrite<-(set_same _ _ w old At).
 apply advance_limit;[exact Valid|exact Run|exact RefGood|rewrite set_same by exact At;exact Link].
Qed.
End SourceDiagnosticPoolReferenceFrames.
Print Assumptions SourceDiagnosticPoolReferenceFrames.initial_good.
