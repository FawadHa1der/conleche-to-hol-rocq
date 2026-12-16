(** Connect the singleton EREC parameter read to the existing logical
    decoder. Only a successful decode of the live prefix is used to rule
    out word wraparound in the two offset calculations. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaHandle AguaLArenaMemory
  AguaLEnvRec AguaLEnvRecReadback AguaLErecStoredFields AguaLFrontNameMeaning
  AguaLPendingNameFrame AguaLPendingNameFields AguaLPendingExprNames.
Import ListNotations X64Words AguaL AguaLArenaHandle AguaLArenaMemory
  AguaLEnvRec AguaLEnvRecReadback AguaLFrontNameMeaning
  AguaLPendingNameFrame AguaLPendingNameFields AguaLPendingExprNames.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingNameHeaders.
Local Notation pool := AguaLEnvRecReadback.active.
Lemma one : Z.to_nat (U (W 1)) = 1%nat.
Proof. reflexivity. Qed.
Local Opaque W U add decode encode.

Lemma loaded m i v n :
  nth_error (pool m) (Z.to_nat (U i)) = Some v ->
  ld64 m (tier0 136) i = Ok n -> v = n.
Proof.
  unfold pool,ld64. rewrite nth_error_firstn,getZ_word.
  destruct ((Z.to_nat (U i) <? Z.to_nat (U (readWord m (tier0 1) (W 129))))%nat);
    [|discriminate].
  intros Cell Load. rewrite Cell in Load. injection Load as Eq. exact Eq.
Qed.
Lemma offset_index m p v j :
  nth_error (pool m) (Z.to_nat (U p) + 3) = Some v -> (j < 4)%nat ->
  (Z.to_nat (U p) + j)%nat = Z.to_nat (U (add p (W (Z.of_nat j)))).
Proof.
  intros Cell Field.
  assert (InPool : (Z.to_nat (U p) + 3 < List.length (pool m))%nat).
  { apply nth_error_Some. rewrite Cell. discriminate. }
  unfold pool in InPool. rewrite firstn_length in InPool.
  pose proof (U_range p). pose proof (U_range (readWord m (tier0 1) (W 129))).
  rewrite (AguaLErecStoredFields.address p 4) by lia. lia.
Qed.
Lemma singleton m base n fields :
  hslice NameKind (pool m) (Z.to_nat (U base)) (Z.to_nat (U (W 1))) = Some fields ->
  ld64 m (tier0 136) base = Ok n ->
  fields = [@decode NameKind n] /\ U n < hmodulus.
Proof.
  rewrite one. unfold hslice. cbn [readHandles seq]. rewrite Nat.add_0_r.
  unfold handleAt. destruct (nth_error (pool m) (Z.to_nat (U base))) as [v|] eqn:Cell;
    [|discriminate].
  destruct (U v <? hmodulus) eqn:Fit;[|discriminate].
  intros Decoded Read. injection Decoded as Eq. pose proof (loaded _ _ _ _ Cell Read) as Same.
  subst v. split;[symmetry;exact Eq|now apply Z.ltb_lt].
Qed.
Theorem decoded m p base n cv :
  decCV (pool m) (Z.to_nat (U p) + 1) = Some cv ->
  ld64 m (tier0 136) (add p (W 2)) = Ok base ->
  ld64 m (tier0 136) (add p (W 3)) = Ok (W 1) ->
  ld64 m (tier0 136) base = Ok n ->
  cvLevels cv = [@decode NameKind n] /\ U n < hmodulus.
Proof.
  intros Header Offset Count Read.
  unfold decCV,hlist,natAt in Header. repeat rewrite <- Nat.add_assoc in Header.
  cbn [Nat.add] in Header.
  destruct (handleAt NameKind (pool m) (Z.to_nat (U p) + 1)) as [key|];[|discriminate].
  destruct (nth_error (pool m) (Z.to_nat (U p) + 2)) as [off|] eqn:B;
    cbn [option_map] in Header;[|discriminate].
  destruct (nth_error (pool m) (Z.to_nat (U p) + 3)) as [cnt|] eqn:C;
    cbn [option_map] in Header;[|discriminate].
  rewrite (offset_index m p cnt 2 C ltac:(lia)) in B.
  rewrite (offset_index m p cnt 3 C ltac:(lia)) in C.
  pose proof (loaded _ _ _ _ B Offset) as Base.
  pose proof (loaded _ _ _ _ C Count) as Size. subst off cnt.
  destruct (hslice NameKind (pool m) (Z.to_nat (U base)) (Z.to_nat (U (W 1)))) as [xs|] eqn:Slice;
    [|discriminate].
  destruct (handleAt ExprKind (pool m) (Z.to_nat (U p) + 4)) as [ty|];[|discriminate].
  injection Header as Eq. subst cv. exact (singleton _ _ _ _ Slice Read).
Qed.
Definition Headers m := forall p, Row m p ->
  exists cv names, decCV (pool m) (Z.to_nat (U p) + 1) = Some cv /\
    Forall2 (FrontNameMeaning m) (map (@encode NameKind) (cvLevels cv)) names.
Theorem tables m : Headers m -> Tables m.
Proof.
  intros Rows n (p & base & RowAt & B & C & Read).
  destruct (Rows p RowAt) as (cv & names & Header & Meanings).
  destruct (decoded _ _ _ _ _ Header B C Read) as [Fields Small].
  rewrite Fields in Meanings. cbn [map] in Meanings.
  rewrite (encode_decode NameKind n Small) in Meanings.
  inversion Meanings as [|x name xs tail At Rest];subst.
  destruct At as [nf Value]. exists nf,name. exact Value.
Qed.
End AguaLPendingNameHeaders.
Print Assumptions AguaLPendingNameHeaders.tables.
