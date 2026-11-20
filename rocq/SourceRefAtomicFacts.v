(** A computed call preserves all other thread slots and returns a full,
    quiescent reference. These facts permit finite sequential schedules. *)
From Stdlib Require Import Arith.PeanoNat.
From ConLeche Require Import SourceRefProtocol SourceRefHistory SourceRefCalls SourceRefAtomic.
Unset Implicit Arguments.
Module SourceRefAtomicFacts.
Module R:=SourceRefProtocol.
Module H:=SourceRefHistory.
Module C:=SourceRefCalls.
Module A:=SourceRefAtomic.
Definition Quiet p:=p=R.Idle \/ exists v,p=R.Returned v.
Definition AllQuiet s:=forall w,Quiet(R.threads s w).
Lemma filled value s:R.Good value s->AllQuiet s->R.cell s=Some value.
Proof.
 intros Valid All;unfold R.Good in Valid;destruct(R.cell s)as[v|]eqn:Cell.
 - destruct Valid as[Equal _];subst v;reflexivity.
 - destruct Valid as[w[Own _]];destruct(All w)as[Idle|[v Returned]];rewrite Idle in Own||rewrite Returned in Own;discriminate.
Qed.
Lemma drive_frame fuel w:forall s out result j,A.drive fuel w s=Some(out,result)->j<>w->R.threads out j=R.threads s j.
Proof.
 induction fuel;intros s out result j Run Different;[discriminate|].
 cbn[A.drive]in Run;destruct(R.tick w s)as[[mid event]|]eqn:Tick;[|discriminate].
 destruct(C.response event)as[value|].
 - inversion Run;subst mid result;eapply C.tick_frame;[exact Tick|exact Different].
 - rewrite(IHfuel mid out result j Run Different);eapply C.tick_frame;[exact Tick|exact Different].
Qed.
Theorem frame w op s out result j:A.run w op s=Some(out,result)->j<>w->R.threads out j=R.threads s j.
Proof.
 unfold A.run;destruct(H.invoke w op s)as[start|]eqn:Call;[|discriminate].
 intros Run Different;rewrite(drive_frame 3 w start out result j Run Different).
 eapply C.invoke_frame;[exact Call|exact Different].
Qed.
Theorem completes w op value s:R.Good value s->AllQuiet s->exists out result,
 A.run w op s=Some(out,result) /\ result=fst(C.answer op value) /\
 R.Good(snd(C.answer op value))out /\ AllQuiet out /\ R.cell out=Some(snd(C.answer op value)).
Proof.
 intros Valid All;destruct(A.completes w op s value(filled value s Valid All)(All w))as[out[result Run]].
 destruct(A.result w op value s out result Valid Run)as[Result[Returned ValidOut]].
 assert(QuietOut:AllQuiet out).
 {intro j;destruct(Nat.eq_dec j w)as[->|Different].
  - right;exists result;exact Returned.
  - rewrite(frame w op s out result j Run Different);apply All. }
 exists out,result;split;[exact Run|split;[exact Result|split;[exact ValidOut|split;[exact QuietOut|eapply filled;eauto]]]].
Qed.
Lemma initial_quiet value:AllQuiet(R.initial value).
Proof. intro w;left;reflexivity. Qed.
End SourceRefAtomicFacts.
Print Assumptions SourceRefAtomicFacts.completes.
