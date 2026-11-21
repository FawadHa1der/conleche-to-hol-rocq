(** ParInstall.RState, the exact tryTake callback, and the values written
    by state.set and read by peekDone. This is the source value protocol; native pointer and
    reference-count refinement is separate. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool.
From ConLeche Require Import SourceTypedRefProtocol SourceTypedRefHistory ExportRoundsSet.
Import ListNotations.
Unset Implicit Arguments.
Module SourceInstallRecordState.
Section Payload.
Context(A:Type).
Inductive RecordState:=Free|Taken|Done(q:A).
Definition take(s:RecordState):bool*RecordState:=match s with
 |Free=>(true,Taken)|_=>(false,s)end.
Definition peek(s:RecordState):option A:=match s with Done q=>Some q|_=>None end.
Definition tryTake(states:list RecordState)k:=match nth_error states k with
 |None=>(false,states)|Some state=>let(answer,next):=take state in
 (answer,ExportRoundsSet.set RecordState states k next)end.
Definition publish states k q:=ExportRoundsSet.set RecordState states k(Done q).
Definition peekDone(states:list RecordState)k:=match nth_error states k with
 |None=>None|Some state=>peek state end.
Theorem take_true s:fst(take s)=true<->s=Free.
Proof. destruct s;cbn[take fst];split;intro;try discriminate;reflexivity. Qed.
Theorem take_nonfree s:snd(take s)<>Free.
Proof. destruct s;discriminate. Qed.
Theorem take_once s:fst(take(snd(take s)))=false.
Proof. destruct s;reflexivity. Qed.
Theorem done_no_claim q:take(Done q)=(false,Done q).
Proof. reflexivity. Qed.
Theorem peek_exact s q:peek s=Some q<->s=Done q.
Proof. destruct s;cbn[peek];split;intro H;try discriminate;congruence. Qed.
Theorem try_take_missing states k:nth_error states k=None->tryTake states k=(false,states).
Proof. intro Missing;unfold tryTake;rewrite Missing;reflexivity. Qed.
Theorem try_take_true states k:fst(tryTake states k)=true<->nth_error states k=Some Free.
Proof.
 unfold tryTake;destruct(nth_error states k)as[state|];[destruct state|];cbn[take fst];
 split;intro H;try discriminate;reflexivity.
Qed.
Theorem claim_release value(s:SourceTypedRefProtocol.State RecordState bool)w held:
 SourceTypedRefProtocol.Good value s->
 SourceTypedRefProtocol.threads s w=SourceTypedRefProtocol.HeldModify take held->
 exists out,SourceTypedRefProtocol.tick w s=Some(out,
 SourceTypedRefProtocol.Modify w value(fst(take value))(snd(take value))) /\
 SourceTypedRefProtocol.Good(snd(take value))out.
Proof. apply(SourceTypedRefHistory.modify_return RecordState bool). Qed.
End Payload.
End SourceInstallRecordState.
Print Assumptions SourceInstallRecordState.try_take_true.
Print Assumptions SourceInstallRecordState.claim_release.
