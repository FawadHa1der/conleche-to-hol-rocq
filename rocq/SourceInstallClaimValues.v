(** Exact value-array effects needed by the global claim owner invariant.
    No source transition restores a claimed record to Free. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import SourceInstallRecordState SourceInstallRecordArray ExportRoundsSet.
Unset Implicit Arguments.
Module SourceInstallClaimValues.
Module R:=SourceInstallRecordState.
Module C:=SourceInstallRecordArray.
Module A:=ExportRoundsSet.
Section Payload.
Context(V:Type).
Local Abbreviation Value:=(R.RecordState V).
Definition Nonfree values key:=exists value,nth_error values key=Some value /\ value<>R.Free V.
Theorem failed values key:fst(R.tryTake V values key)=false->snd(R.tryTake V values key)=values.
Proof.
 unfold R.tryTake;destruct(nth_error values key)as[value|]eqn:At;[destruct value|];cbn[R.take fst snd];intro Reply;try discriminate;try reflexivity.
 all:apply C.set_same;exact At.
Qed.
Theorem succeeded values key:fst(R.tryTake V values key)=true->
 nth_error values key=Some(R.Free V) /\ snd(R.tryTake V values key)=A.set Value values key(R.Taken V).
Proof.
 intro Reply;pose proof(proj1(R.try_take_true V values key)Reply)as At.
 split;[exact At|unfold R.tryTake;rewrite At;reflexivity].
Qed.
Lemma same values key value old:nth_error values key=Some old->
 nth_error(A.set Value values key value)key=Some value.
Proof.
 intro At;rewrite A.lookup,Nat.eqb_refl.
 assert(Bound:(key<?length values)=true)by(apply Nat.ltb_lt,nth_error_Some;rewrite At;discriminate).
 rewrite Bound;reflexivity.
Qed.
Lemma other values key value index:key<>index->
 nth_error(A.set Value values key value)index=nth_error values index.
Proof. intro Different;rewrite A.lookup;assert((index=?key)=false)by(apply Nat.eqb_neq;congruence);rewrite H;reflexivity. Qed.
Theorem taken_nonfree values key index:Nonfree values index->Nonfree(snd(R.tryTake V values key))index.
Proof.
 intro Old;destruct(fst(R.tryTake V values key))eqn:Reply.
 - destruct(succeeded values key Reply)as[Free Next];rewrite Next.
   destruct(Nat.eq_dec key index)as[Equal|Different].
   + subst index;exists(R.Taken V);split;[eapply same;exact Free|discriminate].
   + destruct Old as[value[At NotFree]];exists value;rewrite other by exact Different;split;assumption.
 - rewrite(failed values key Reply);exact Old.
Qed.
Theorem published_nonfree values key q index:Nonfree values index->Nonfree(R.publish V values key q)index.
Proof.
 intros[value[At NotFree]];unfold R.publish;destruct(Nat.eq_dec key index)as[Equal|Different].
 - subst index;exists(R.Done V q);split;[eapply same;exact At|discriminate].
 - exists value;change(nth_error(A.set Value values key(R.Done V q))index=Some value /\ value<>R.Free V).
   rewrite other by exact Different;split;assumption.
Qed.
Theorem fresh values key:Nonfree values key->nth_error values key<>Some(R.Free V).
Proof. intros[value[At NotFree]]Free;rewrite At in Free;injection Free as Equal;contradiction. Qed.
End Payload.
End SourceInstallClaimValues.
Print Assumptions SourceInstallClaimValues.taken_nonfree.
Print Assumptions SourceInstallClaimValues.published_nonfree.
