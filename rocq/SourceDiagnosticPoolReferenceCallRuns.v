(** Bundled reference calls expand to actual pool transitions. The reply
    event is derived from the concrete reference protocol, never supplied. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool.
From ConLeche Require Import SourceDiagnosticPoolReferences SourceRefAtomic SourceRefCalls SourceRefProtocol
 SourceRefHistory SourceDiagnosticPoolInterleaving CachedPending ExportRoundsSet.
Import ListNotations.
Unset Implicit Arguments.
Module SourceDiagnosticPoolReferenceCallRuns.
Import SourceDiagnosticPoolReferences.
Module A:=SourceRefAtomic.
Definition claimed (pcs:list CachedPending.Pending) t k:=match nth_error pcs k with
 |None=>mkWorker(Nat.pred(remaining t))(Plain P.Done)(claims t++[(k,0)])(rows t)
 |Some _=>mkWorker(Nat.pred(remaining t))(Plain(P.Claimed k))(claims t)(rows t)end.
Definition claim_out pcs s w t ref k:=withNext s ref(R.Modify w k k(S k))
 (ExportRoundsSet.set Worker(workers s)w(claimed pcs t k)).
Definition read_out s w t k ref observed:=withLimit s ref(R.Read w observed)
 (ExportRoundsSet.set Worker(workers s)w(mkWorker(remaining t)(Plain(P.Read k observed))(claims t)(rows t))).
Definition lower_out s w t k observed r ref:=withLimit s ref(R.Modify w(limitShadow s)0(Nat.min(limitShadow s)k))
 (ExportRoundsSet.set Worker(workers s)w(mkWorker(remaining t)(Plain(P.Published k observed r))(claims t)(rows t))).
Theorem claim mode fe pcs fuel:forall s w t ref k,nth_error(workers s)w=Some t->control t=Claiming->
 R.Good(cursorShadow s)(nextRef s)->C.Active H.claim(R.threads(nextRef s)w)->
 A.drive fuel w(nextRef s)=Some(ref,k)->Runs mode fe pcs s(claim_out pcs s w t ref k).
Proof.
 induction fuel;intros s w t ref k At Control Good Active Run;[discriminate|].
 cbn[A.drive]in Run;destruct(R.tick w(nextRef s))as[[mid event]|]eqn:Tick;[|discriminate].
 destruct(C.step(cursorShadow s)(nextRef s)w H.claim mid event Good Active Tick)as[[Silent[Next GoodMid]]|[Reply[Returned GoodMid]]].
 - subst event;cbn[C.response]in Run.
   eapply step with(mid:=withNext s mid R.Silent(workers s))(w:=w).
   + unfold tick;rewrite At,Control,Tick;reflexivity.
   + exact(IHfuel(withNext s mid R.Silent(workers s))w t ref k At Control GoodMid Next Run).
 - subst event;rewrite C.reply_response in Run;cbn[C.answer H.claim fst snd]in Run.
   inversion Run;subst ref k;eapply step with(w:=w);[|constructor].
   unfold tick;rewrite At,Control,Tick;reflexivity.
Qed.
Theorem read mode fe pcs fuel:forall s w t k ref observed,nth_error(workers s)w=Some t->control t=Reading k->
 R.Good(limitShadow s)(limitRef s)->C.Active H.Get(R.threads(limitRef s)w)->
 A.drive fuel w(limitRef s)=Some(ref,observed)->Runs mode fe pcs s(read_out s w t k ref observed).
Proof.
 induction fuel;intros s w t k ref observed At Control Good Active Run;[discriminate|].
 cbn[A.drive]in Run;destruct(R.tick w(limitRef s))as[[mid event]|]eqn:Tick;[|discriminate].
 destruct(C.step(limitShadow s)(limitRef s)w H.Get mid event Good Active Tick)as[[Silent[Next GoodMid]]|[Reply[Returned GoodMid]]].
 - subst event;cbn[C.response]in Run.
   eapply step with(mid:=withLimit s mid R.Silent(workers s))(w:=w).
   + unfold tick;rewrite At,Control,Tick;reflexivity.
   + exact(IHfuel(withLimit s mid R.Silent(workers s))w t k ref observed At Control GoodMid Next Run).
 - subst event;rewrite C.reply_response in Run;cbn[C.answer]in Run.
   inversion Run;subst ref observed;eapply step with(w:=w);[|constructor].
   unfold tick;rewrite At,Control,Tick;reflexivity.
Qed.
Theorem lower mode fe pcs fuel:forall s w t k observed r ref value,nth_error(workers s)w=Some t->control t=Lowering k observed r->
 R.Good(limitShadow s)(limitRef s)->C.Active(H.lower k)(R.threads(limitRef s)w)->
 A.drive fuel w(limitRef s)=Some(ref,value)->Runs mode fe pcs s(lower_out s w t k observed r ref).
Proof.
 induction fuel;intros s w t k observed r ref value At Control Good Active Run;[discriminate|].
 cbn[A.drive]in Run;destruct(R.tick w(limitRef s))as[[mid event]|]eqn:Tick;[|discriminate].
 destruct(C.step(limitShadow s)(limitRef s)w(H.lower k)mid event Good Active Tick)as[[Silent[Next GoodMid]]|[Reply[Returned GoodMid]]].
 - subst event;cbn[C.response]in Run.
   eapply step with(mid:=withLimit s mid R.Silent(workers s))(w:=w).
   + unfold tick;rewrite At,Control,Tick;reflexivity.
   + exact(IHfuel(withLimit s mid R.Silent(workers s))w t k observed r ref value At Control GoodMid Next Run).
 - subst event;rewrite C.reply_response in Run;cbn[C.answer H.lower fst snd]in Run.
   inversion Run;subst ref value;eapply step with(w:=w);[|constructor].
   unfold tick;rewrite At,Control,Tick;reflexivity.
Qed.
End SourceDiagnosticPoolReferenceCallRuns.
Print Assumptions SourceDiagnosticPoolReferenceCallRuns.claim.
Print Assumptions SourceDiagnosticPoolReferenceCallRuns.read.
Print Assumptions SourceDiagnosticPoolReferenceCallRuns.lower.
