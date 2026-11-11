(** The exact sequential-layout guard, without adding a ctlf domain premise.
    Its positive/domain, minimum and relative-table clauses are separated
    for the concrete layout and heap representation proofs. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLBceFacts AguaLHeapWrites AguaLTable
  AguaLPhysicalLayout AguaLAbiLayout AguaLAbiSequential.
Import ListNotations X64Words AguaLBceFacts AguaLHeapWrites AguaLTable
  AguaLPhysicalLayout AguaLAbiLayout AguaLAbiSequential.
Open Scope nat_scope.
Unset Implicit Arguments.
Module AguaLAbiSequentialFacts.
Lemma option_none_true {A} (v:option A) : optionIsNone v=true <-> v=None.
Proof. destruct v; cbn; split; congruence. Qed.
Lemma seq_params_spec t out hdrf ctlf hw : seqParamsOk t out hdrf ctlf hw=true ->
  dom64 t (AguaL.tier0 out)=true /\ dom64 t (AguaL.tier0 hdrf)=true /\
  hdrf<>out /\ hdrf<>ctlf /\ hw<=abiWords.
Proof.
  unfold seqParamsOk; rewrite !andb_true_iff,!negb_true_iff,!Nat.eqb_neq,!Nat.leb_le,!Nat.eqb_eq.
  tauto.
Qed.
Lemma seq_params_min t out hdrf ctlf hw : seqParamsOk t out hdrf ctlf hw=true ->
  min64 t (AguaL.tier0 out)=0 /\ min64 t (AguaL.tier0 ctlf)=0 /\ min64 t (AguaL.tier0 hdrf)<=hw.
Proof. unfold seqParamsOk; rewrite !andb_true_iff,!Nat.eqb_eq,!Nat.leb_le; tauto. Qed.
Lemma seq_params_tbl t out hdrf ctlf hw : seqParamsOk t out hdrf ctlf hw=true ->
  tbl64 t (AguaL.tier0 out)=None /\ tbl64 t (AguaL.tier0 hdrf)=None /\ tbl64 t (AguaL.tier0 ctlf)=None.
Proof. unfold seqParamsOk; rewrite !andb_true_iff,!option_none_true; tauto. Qed.
Lemma seq_tbl_other t out hdrf ctlf hw a offset : seqParamsOk t out hdrf ctlf hw=true ->
  tbl64 t a=Some offset -> a<>AguaL.tier0 out /\ a<>AguaL.tier0 hdrf /\ a<>AguaL.tier0 ctlf.
Proof. intros Params At; destruct (seq_params_tbl t out hdrf ctlf hw Params) as [Out [Hdr Ctl]]; repeat split; congruence. Qed.
Lemma seq_empty_spec out ctlf a : seqEmpty out ctlf a=true <-> a=AguaL.tier0 out \/ a=AguaL.tier0 ctlf.
Proof.
  unfold seqEmpty; rewrite orb_true_iff; split.
  - intros [H|H]; [left|right]; apply tierEq_eq,H.
  - intros [Out|Ctl]; [rewrite Out; left|rewrite Ctl; right]; apply tierEq_self.
Qed.
Lemma seq_empty_false out ctlf a : seqEmpty out ctlf a=false <-> a<>AguaL.tier0 out /\ a<>AguaL.tier0 ctlf.
Proof.
  rewrite <-not_true_iff_false,seq_empty_spec; tauto.
Qed.
Lemma seq_byte_address t base out hdrf ctlf hw p : p<nb t ->
  arrayAddress (seqLayout t base out hdrf ctlf hw) p=0.
Proof. intro P; cbn [seqLayout arrayAddress]; rewrite (proj2 (Nat.ltb_lt p (nb t)) P); reflexivity. Qed.
Lemma seq_byte_size t base out hdrf ctlf hw p : p<nb t ->
  arraySize (seqLayout t base out hdrf ctlf hw) p=0.
Proof. intro P; cbn [seqLayout arraySize]; rewrite (proj2 (Nat.ltb_lt p (nb t)) P); reflexivity. Qed.
Lemma seq_byte_empty t base out hdrf ctlf hw p x : p<nb t ->
  ~InArray (seqLayout t base out hdrf ctlf hw) p x.
Proof.
  intro P; unfold InArray; rewrite seq_byte_address,seq_byte_size by exact P; lia.
Qed.
Lemma seq_word_address t base out hdrf ctlf hw p : nb t<=p ->
  arrayAddress (seqLayout t base out hdrf ctlf hw) p=
    if seqEmpty out ctlf (wAt t p) then 0 else
    if AguaL.tierEq (wAt t p) (AguaL.tier0 hdrf) then base+abiSlot*abiSlot64 t out else base+abiOff t p.
Proof. intro P; cbn [seqLayout arrayAddress]; rewrite (proj2 (Nat.ltb_ge p (nb t)) P); reflexivity. Qed.
Lemma seq_word_size t base out hdrf ctlf hw p : nb t<=p ->
  arraySize (seqLayout t base out hdrf ctlf hw) p=
    if seqEmpty out ctlf (wAt t p) then 0 else
    if AguaL.tierEq (wAt t p) (AguaL.tier0 hdrf) then hw else abiSz t (wAt t p).
Proof. intro P; cbn [seqLayout arraySize]; rewrite (proj2 (Nat.ltb_ge p (nb t)) P); reflexivity. Qed.
Print Assumptions seq_params_spec.
Print Assumptions seq_word_size.
End AguaLAbiSequentialFacts.
