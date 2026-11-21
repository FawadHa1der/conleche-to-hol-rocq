(** Source peekDone over a record-reference array. Reads execute the
    typed get protocol and preserve every stored packet and ready reference. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import SourceTypedRefProtocol SourceInstallRecordState SourceInstallRecordCalls ExportRoundsSet.
Unset Implicit Arguments.
Module SourceInstallReadArray.
Module T:=SourceTypedRefProtocol.
Module S:=SourceInstallRecordState.
Module R:=SourceInstallRecordCalls.
Section Payload.
Context(A:Type).
Definition Ref:=T.State(S.RecordState A)bool.
Definition peek(refs:list Ref)w k:option(list Ref*option A):=match nth_error refs k with
 |None=>Some(refs,None)|Some ref=>match R.peek A w ref with
   |Some(out,q)=>Some(ExportRoundsSet.set Ref refs k out,q)|None=>None end end.
Definition Ready n(q:nat->A)(refs:list Ref):=length refs=n /\ forall j,j<n->exists ref,
 nth_error refs j=Some ref /\ R.Ready A(S.Done A(q j))ref.
Theorem complete n q refs w k:Ready n q refs->k<n->exists next,
 peek refs w k=Some(next,Some(q k)) /\ Ready n q next.
Proof.
 intros[Size All]Inside;destruct(All k Inside)as[ref[At Good]].
 destruct(R.peek_complete A w(S.Done A(q k))ref Good)as[out[Read Valid]].
 cbn[S.peek]in Read.
 exists(ExportRoundsSet.set Ref refs k out);split.
 - unfold peek;rewrite At,Read;reflexivity.
 - split;[rewrite ExportRoundsSet.size;exact Size|].
   intros j Bound;destruct(Nat.eq_dec j k)as[->|Different].
   + exists out;split;[|exact Valid].
     rewrite ExportRoundsSet.lookup,Nat.eqb_refl;assert(InRange:(k<?length refs)=true)by(apply Nat.ltb_lt;lia).
     rewrite InRange;reflexivity.
   + destruct(All j Bound)as[old[Found OldGood]];exists old;split;[|exact OldGood].
     rewrite ExportRoundsSet.lookup;assert(Neq:(j=?k)=false)by(apply Nat.eqb_neq;exact Different).
     rewrite Neq;exact Found.
Qed.
End Payload.
End SourceInstallReadArray.
Print Assumptions SourceInstallReadArray.complete.
