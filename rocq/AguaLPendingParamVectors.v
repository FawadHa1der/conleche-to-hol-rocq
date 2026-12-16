(** Readability of the full parameter vector follows from the live
    environment header and its list of logical name meanings. The
    recursive slp_go step consumes one element of this vector. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaHandle AguaLArenaMemory
  AguaLEnvRec AguaLEnvRecReadback AguaLErecStoredFields AguaLFrontNameMeaning
  AguaLPendingNameFrame AguaLPendingNameFields AguaLPendingExprNames AguaLPendingNameHeaders.
Import ListNotations X64Words AguaL AguaLArenaHandle AguaLArenaMemory
  AguaLEnvRec AguaLEnvRecReadback AguaLFrontNameMeaning
  AguaLPendingNameFrame AguaLPendingNameFields.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingParamVectors.
Module H := AguaLPendingNameHeaders.
Local Notation pool := AguaLEnvRecReadback.active.

Definition Span m base count :=
  forall j n, 0 <= j < U count -> ld64 m (tier0 136) (add base (W j)) = Ok n ->
    Readable m n.
Definition Table m := forall p base count, Row m p ->
  ld64 m (tier0 136) (add p (W 2)) = Ok base ->
  ld64 m (tier0 136) (add p (W 3)) = Ok count -> Span m base count.
Lemma zero : U (W 0) = 0.
Proof. reflexivity. Qed.
Lemma one : U (W 1) = 1.
Proof. reflexivity. Qed.
Local Opaque W U add sub decode encode ld64.

Lemma head m base count n :
  Span m base count -> count <> W 0 -> ld64 m (tier0 136) base = Ok n -> Readable m n.
Proof.
  intros Vector Nonzero Load. apply (Vector 0 n);[|now rewrite add_zero].
  pose proof (U_range count). assert (U count <> 0).
  { intro Eq. apply Nonzero. apply U_injective. now rewrite zero. } lia.
Qed.
Lemma tail m base count :
  Span m base count -> count <> W 0 -> Span m (add base (W 1)) (sub count (W 1)).
Proof.
  intros Vector Nonzero j n Index Load.
  pose proof (U_range count). assert (U count <> 0).
  { intro Eq. apply Nonzero. apply U_injective. now rewrite zero. }
  rewrite sub_unsigned,one,Z.mod_small in Index by lia.
  apply (Vector (1+j) n);[lia|].
  rewrite add_assoc in Load. assert (add (W 1) (W j) = W (1+j)) as Inc.
  { apply U_injective. rewrite add_unsigned,one,!U_W,(Z.mod_small j wordModulus) by lia. reflexivity. }
  now rewrite Inc in Load.
Qed.
Lemma preserved m t : Frame m t -> Table m -> Table t.
Proof.
  intros Frame0 Before p base count Pointer B C j n Index Load.
  rewrite (load _ _ 136 _ Frame0 (or_introl eq_refl)) in B.
  rewrite (load _ _ 136 _ Frame0 (or_introl eq_refl)) in C.
  rewrite (load _ _ 136 _ Frame0 (or_introl eq_refl)) in Load.
  exact (readable _ _ _ Frame0
    (Before _ _ _ (row_transfer _ _ _ Frame0 Pointer) B C j n Index Load)).
Qed.
Lemma singleton m : Table m -> AguaLPendingExprNames.Tables m.
Proof.
  intros Before n (p & base & Pointer & B & C & Load).
  exact (head _ _ _ _ (Before _ _ _ Pointer B C) ltac:(intro E;apply (f_equal U) in E;
    rewrite one,zero in E;discriminate) Load).
Qed.

Lemma cell m start js levels :
  readHandles NameKind (pool m) start js = Some levels ->
  forall i, In i js -> exists h,
    handleAt NameKind (pool m) (start + i) = Some h /\ In h levels.
Proof.
  revert levels. induction js as [|j rest IH];intros levels Slice i Place;[contradiction|].
  cbn [readHandles] in Slice.
  destruct (handleAt NameKind (pool m) (start+j)) as [h|] eqn:H0;[|discriminate].
  destruct (readHandles NameKind (pool m) start rest) as [xs|] eqn:Tail;[|discriminate].
  injection Slice as Same. subst levels. destruct Place as [<-|Inside].
  - exists h. split;[exact H0|now left].
  - destruct (IH xs ltac:(first [exact Tail|reflexivity]) i Inside) as (v & Here & Listed).
    exists v. split;[exact Here|now right].
Qed.
Lemma meanings m xs names :
  Forall2 (FrontNameMeaning m) xs names -> forall n, In n xs -> Readable m n.
Proof.
  intros Meanings. induction Meanings as [|x name xs rest Read More IH];intros n InList;
    [contradiction|]. destruct InList as [<-|Inside];[|exact (IH _ Inside)].
  destruct Read as [nf Value]. exists nf,name. exact Value.
Qed.
Lemma vector m base count levels names :
  hslice NameKind (pool m) (Z.to_nat (U base)) (Z.to_nat (U count)) = Some levels ->
  Forall2 (FrontNameMeaning m) (map (@encode NameKind) levels) names ->
  Span m base count.
Proof.
  intros Slice Named j n Index Load.
  destruct (cell m _ _ _ Slice (Z.to_nat j) ltac:(apply in_seq;lia))
    as (h & Place & Listed). unfold handleAt in Place.
  destruct (nth_error (pool m) (Z.to_nat (U base) + Z.to_nat j)) as [w|] eqn:Cell;
    [|discriminate].
  destruct (U w <? hmodulus) eqn:Small;[|discriminate]. apply Z.ltb_lt in Small.
  injection Place as Equal. subst h.
  assert (Bound : (Z.to_nat (U base) + Z.to_nat j < List.length (pool m))%nat).
  { apply nth_error_Some. rewrite Cell. discriminate. }
  unfold pool in Bound. rewrite firstn_length in Bound.
  pose proof (U_range base). pose proof (U_range (readWord m (tier0 1) (W 129))).
  assert (Offset : (Z.to_nat (U base) + Z.to_nat j)%nat = Z.to_nat (U (add base (W j)))).
  { rewrite (AguaLErecStoredFields.address base (j+1)) by lia. lia. }
  rewrite Offset in Cell. pose proof (H.loaded _ _ _ _ Cell Load) as Equal. subst w.
  apply (meanings _ _ _ Named). rewrite <- (encode_decode NameKind n Small).
  exact (in_map (@encode NameKind) levels _ Listed).
Qed.

Theorem tables m : H.Headers m -> Table m.
Proof.
  intros Headers p base count Pointer B C.
  destruct (Headers _ Pointer) as (cv & names & Header & Meaning).
  unfold decCV,hlist,natAt in Header. repeat rewrite <- Nat.add_assoc in Header.
  cbn [Nat.add] in Header.
  destruct (handleAt NameKind (pool m) (Z.to_nat (U p) + 1)) as [key|];[|discriminate].
  destruct (nth_error (pool m) (Z.to_nat (U p) + 2)) as [off|] eqn:O0;
    cbn [option_map] in Header;[|discriminate].
  destruct (nth_error (pool m) (Z.to_nat (U p) + 3)) as [cnt|] eqn:C0;
    cbn [option_map] in Header;[|discriminate].
  rewrite (H.offset_index m p cnt 2 C0 ltac:(lia)) in O0.
  rewrite (H.offset_index m p cnt 3 C0 ltac:(lia)) in C0.
  pose proof (H.loaded _ _ _ _ O0 B) as Base.
  pose proof (H.loaded _ _ _ _ C0 C) as Size. subst off cnt.
  destruct (hslice NameKind (pool m) (Z.to_nat (U base)) (Z.to_nat (U count))) as [xs|] eqn:Slice;
    [|discriminate].
  destruct (handleAt ExprKind (pool m) (Z.to_nat (U p) + 4)) as [ty|];[|discriminate].
  injection Header as Eq. subst cv. exact (vector _ _ _ _ _ Slice Meaning).
Qed.
End AguaLPendingParamVectors.
Print Assumptions AguaLPendingParamVectors.tables.
