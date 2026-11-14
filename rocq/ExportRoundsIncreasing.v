(** Local increasing keys and first-key guards imply the source serial order. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import ScanTypes ExportRoundsCounters ExportRoundsCounterOrder ExportRoundsRecordKeys ExportRoundsKeysFind.
Import ListNotations ScanTypes ExportRoundsCounters ExportRoundsCounterOrder.
Unset Implicit Arguments.
Module ExportRoundsIncreasing.
Lemma ids_cons t r rs:ExportRoundsRecordKeys.idsT(wt t)(r::rs)=
 match idAt t r with Some i=>i::ExportRoundsRecordKeys.idsT(wt t)rs|None=>ExportRoundsRecordKeys.idsT(wt t)rs end.
Proof. reflexivity. Qed.
Theorem from_ids records:forall c,
 (forall t,ExportRoundsKeysFind.Strict(ExportRoundsRecordKeys.idsT(wt t)records)/\
   forall i,nth_error(ExportRoundsRecordKeys.idsT(wt t)records)0=Some i->atTable c t<=i)->Increasing c records.
Proof.
 induction records as[|r rs IH];intros c All;[exact I|];split.
 - apply fits_at;intros t i Id;destruct(All t)as[Strict Head];apply Head;rewrite ids_cons,Id;reflexivity.
 - apply IH;intro t;destruct(All t)as[Strict Head];rewrite ids_cons in Strict,Head;destruct(idAt t r)as[i|]eqn:Id;split.
   + intros a b Before Bound;exact(Strict(S a)(S b)ltac:(lia)ltac:(cbn[length];lia)).
   + intros j Found;rewrite step_at,Id.
     assert(Inside:0<length(ExportRoundsRecordKeys.idsT(wt t)rs))by(apply nth_error_Some;rewrite Found;discriminate).
     pose proof(Strict 0 1 ltac:(lia)ltac:(cbn[length];lia))as Less;cbn[nth]in Less.
     apply nth_error_nth with(d:=0)in Found;rewrite Found in Less;lia.
   + exact Strict.
   + intros j Found;rewrite step_at,Id;apply Head;exact Found.
Qed.
Theorem append left:forall c right,Increasing c left->Increasing(stepAll c left)right->Increasing c(left++right).
Proof. induction left as[|r rs IH];intros c right Left Right;[exact Right|destruct Left as[Fit Rest];split;[exact Fit|apply IH;assumption]]. Qed.
Theorem chunks(chunks:list(list LineRec)):forall c,
 (forall i rs,nth_error chunks i=Some rs->Increasing(stepAll c(concat(firstn i chunks)))rs)->Increasing c(concat chunks).
Proof.
 induction chunks as[|rs chunks IH];intros c All;[exact I|];cbn[concat].
 apply append;[exact(All 0 rs eq_refl)|apply IH].
 intros i tail Found;pose proof(All(S i)tail Found)as Inc.
 cbn[firstn concat]in Inc;rewrite stepAll_append in Inc;exact Inc.
Qed.
Lemma prefix_concat A(chunks:list(list A))i:firstn(length(concat(firstn i chunks)))(concat chunks)=concat(firstn i chunks).
Proof.
 assert(Split:concat chunks=concat(firstn i chunks)++concat(skipn i chunks))by(rewrite<-concat_app,firstn_skipn;reflexivity).
 rewrite Split,firstn_app,firstn_all,Nat.sub_diag;cbn[firstn];apply app_nil_r.
Qed.
End ExportRoundsIncreasing.
Print Assumptions ExportRoundsIncreasing.from_ids.
Print Assumptions ExportRoundsIncreasing.chunks.
