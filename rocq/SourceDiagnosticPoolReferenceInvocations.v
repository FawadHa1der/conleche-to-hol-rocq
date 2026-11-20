(** Concrete invocation plus the computed call body implements one complete
    worker reference operation, including its exact returned worker state. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import SourceDiagnosticPoolReferences SourceDiagnosticPoolReferenceCallRuns SourceRefAtomic SourceRefCalls
 SourceRefProtocol SourceRefHistory SourceDiagnosticPoolInterleaving CachedPoolOne ExportRoundsSet.
Import ListNotations.
Unset Implicit Arguments.
Module SourceDiagnosticPoolReferenceInvocations.
Import SourceDiagnosticPoolReferences.
Module A:=SourceRefAtomic.
Module L:=SourceDiagnosticPoolReferenceCallRuns.
Lemma overwrite B(xs:list B):forall w a b,ExportRoundsSet.set B(ExportRoundsSet.set B xs w a)w b=ExportRoundsSet.set B xs w b.
Proof. induction xs as[|x xs IH];intros[|w]a b;cbn[ExportRoundsSet.set];try reflexivity;f_equal;apply IH. Qed.
Lemma lookup B(xs:list B)w old next:nth_error xs w=Some old->nth_error(ExportRoundsSet.set B xs w next)w=Some next.
Proof.
 intro At;rewrite ExportRoundsSet.lookup,Nat.eqb_refl.
 assert(Bound:w<length xs)by(apply nth_error_Some;rewrite At;discriminate).
 apply Nat.ltb_lt in Bound;rewrite Bound;reflexivity.
Qed.
Theorem claim mode fe pcs s w t fuel ref k:nth_error(workers s)w=Some t->control t=Plain P.Idle->remaining t=S fuel->
 R.Good(cursorShadow s)(nextRef s)->A.run w H.claim(nextRef s)=Some(ref,k)->Runs mode fe pcs s(L.claim_out pcs s w t ref k).
Proof.
 intros At Control Fuel Good Run;unfold A.run in Run;destruct(H.invoke w H.claim(nextRef s))as[startRef|]eqn:Invoke;[|discriminate].
 set(pending:=mkWorker(remaining t)Claiming(claims t)(rows t)).
 set(start:=withNext s startRef R.Silent(ExportRoundsSet.set Worker(workers s)w pending)).
 assert(StartAt:nth_error(workers start)w=Some pending)by(apply lookup with(old:=t);exact At).
 pose proof(L.claim mode fe pcs 3 start w pending ref k StartAt eq_refl
  (H.invoke_valid _ _ _ _ _ Good Invoke)(C.invoke_active _ _ _ _ Invoke)Run)as Body.
 unfold L.claim_out,L.claimed,start,pending,withNext in Body;
 cbn[cursorShadow limitShadow nextRef limitRef workers remaining claims rows after]in Body;rewrite overwrite in Body.
 eapply step with(mid:=start)(w:=w);[|exact Body].
 unfold tick;rewrite At,Control,Fuel,Invoke;unfold start,pending;rewrite Fuel;reflexivity.
Qed.
Theorem read mode fe pcs s w t k ref observed:nth_error(workers s)w=Some t->control t=Plain(P.Claimed k)->
 R.Good(limitShadow s)(limitRef s)->A.run w H.Get(limitRef s)=Some(ref,observed)->Runs mode fe pcs s(L.read_out s w t k ref observed).
Proof.
 intros At Control Good Run;unfold A.run in Run;destruct(H.invoke w H.Get(limitRef s))as[startRef|]eqn:Invoke;[|discriminate].
 set(pending:=mkWorker(remaining t)(Reading k)(claims t)(rows t)).
 set(start:=withLimit s startRef R.Silent(ExportRoundsSet.set Worker(workers s)w pending)).
 assert(StartAt:nth_error(workers start)w=Some pending)by(apply lookup with(old:=t);exact At).
 pose proof(L.read mode fe pcs 3 start w pending k ref observed StartAt eq_refl
  (H.invoke_valid _ _ _ _ _ Good Invoke)(C.invoke_active _ _ _ _ Invoke)Run)as Body.
 unfold L.read_out,start,pending,withLimit in Body;
 cbn[cursorShadow limitShadow nextRef limitRef workers remaining claims rows after]in Body;rewrite overwrite in Body.
 eapply step with(mid:=start)(w:=w);[|exact Body].
 unfold tick;rewrite At,Control,Invoke;reflexivity.
Qed.
Theorem lower mode fe pcs s w t k observed r ref value:nth_error(workers s)w=Some t->control t=Plain(P.Computed k observed r)->
 P.bad nat r=true->R.Good(limitShadow s)(limitRef s)->
 A.run w(H.lower k)(limitRef s)=Some(ref,value)->Runs mode fe pcs s(L.lower_out s w t k observed r ref).
Proof.
 intros At Control Bad Good Run;unfold A.run in Run;destruct(H.invoke w(H.lower k)(limitRef s))as[startRef|]eqn:Invoke;[|discriminate].
 set(pending:=mkWorker(remaining t)(Lowering k observed r)(claims t)(rows t)).
 set(start:=withLimit s startRef R.Silent(ExportRoundsSet.set Worker(workers s)w pending)).
 assert(StartAt:nth_error(workers start)w=Some pending)by(apply lookup with(old:=t);exact At).
 pose proof(L.lower mode fe pcs 3 start w pending k observed r ref value StartAt eq_refl
  (H.invoke_valid _ _ _ _ _ Good Invoke)(C.invoke_active _ _ _ _ Invoke)Run)as Body.
 unfold L.lower_out,start,pending,withLimit in Body;
 cbn[cursorShadow limitShadow nextRef limitRef workers remaining claims rows after]in Body;rewrite overwrite in Body.
 eapply step with(mid:=start)(w:=w);[|exact Body].
 unfold tick;rewrite At,Control,Bad,Invoke;reflexivity.
Qed.
End SourceDiagnosticPoolReferenceInvocations.
Print Assumptions SourceDiagnosticPoolReferenceInvocations.claim.
Print Assumptions SourceDiagnosticPoolReferenceInvocations.read.
Print Assumptions SourceDiagnosticPoolReferenceInvocations.lower.
