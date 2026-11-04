(** Derive descriptor domains, inverse positions, and adjacent tier offsets
    from the actual table's checked finite layout. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat NArith.NArith ZArith.ZArith micromega.Lia.
From ConLeche Require Import AguaL AguaLBceFacts AguaLFunctionTrees AguaLCompileContext AguaLCompileExpr AguaLTier AguaLTable.
Import ListNotations AguaLBceFacts AguaLFunctionTrees AguaLCompileContext AguaLCompileExpr AguaLTier AguaLTable.
Set Implicit Arguments.
Module AguaLTableFacts.
Lemma wAt_nth t p a : nth_error (arrAt t) p=Some a -> wAt t p=a.
Proof. intro E; unfold wAt,arrayAtD; eapply nth_error_nth,E. Qed.
Theorem table_find_some t key pos : treeFind key (lmap t)=Some pos -> pos<nb t+nw t /\ arrayCode (wAt t pos)=key.
Proof.
  intro Found; destruct (layout_check_parts t) as [_ [All _]].
  pose proof (@tree_all_find _ _ _ _ All Found) as Entry; apply andb_true_iff in Entry; destruct Entry as [Bound Eq].
  apply Nat.ltb_lt in Bound; apply optionN_eq_true in Eq.
  destruct (nth_error (arrAt t) pos) as [a|] eqn:At; [|discriminate].
  cbn [option_map] in Eq; injection Eq as Code; rewrite (@wAt_nth t pos a At); auto.
Qed.
Lemma table_find_code t a p : treeFind (arrayCode a) (lmap t)=Some p -> wAt t p=a.
Proof. intro Found; apply arrayCode_injective; exact (proj2 (@table_find_some t (arrayCode a) p Found)). Qed.
Lemma table_find_wAt t p : p<nb t+nw t -> treeFind (arrayCode (wAt t p)) (lmap t)=Some p.
Proof. exact (proj1 (proj2 (proj2 (layout_check_parts t))) p). Qed.
Lemma table_dom64_find t a : dom64 t a=true -> exists p,treeFind (arrayCode a) (lmap t)=Some p /\ nb t<=p.
Proof. unfold dom64; destruct (treeFind (arrayCode a) (lmap t)) as [p|] eqn:Find; [intro H; apply Nat.leb_le in H; eauto|discriminate]. Qed.
Lemma table_dom8_find t a : dom8 t a=true -> exists p,treeFind (arrayCode (AguaL.tier0 a)) (lmap t)=Some p /\ p<nb t.
Proof. unfold dom8; destruct (treeFind (arrayCode (AguaL.tier0 a)) (lmap t)) as [p|] eqn:Find; [intro H; apply Nat.ltb_lt in H; eauto|discriminate]. Qed.
Lemma table_pos64_found t a p : treeFind (arrayCode a) (lmap t)=Some p -> pos64 t a=p.
Proof. unfold pos64; intro Found; rewrite Found; reflexivity. Qed.
Theorem table_pos64_bounds t a : dom64 t a=true -> nb t<=pos64 t a /\ pos64 t a<nb t+nw t.
Proof.
  intro H; destruct (@table_dom64_find t a H) as [p [Find Lower]]; rewrite (@table_pos64_found t _ _ Find).
  split; [exact Lower|exact (proj1 (@table_find_some t _ _ Find))].
Qed.
Theorem table_wAt_pos64 t a : dom64 t a=true -> wAt t (pos64 t a)=a.
Proof. intro H; destruct (@table_dom64_find t a H) as [p [Find _]]; rewrite (@table_pos64_found t _ _ Find); apply table_find_code,Find. Qed.
Theorem table_pos8_bounds t a : dom8 t a=true -> pos8 t a<nb t.
Proof. intro H; destruct (@table_dom8_find t a H) as [p [Find Bound]]; unfold pos8; rewrite (@table_pos64_found t _ _ Find); exact Bound. Qed.
Theorem table_wAt_pos8 t a : dom8 t a=true -> wAt t (pos8 t a)=AguaL.tier0 a.
Proof. intro H; destruct (@table_dom8_find t a H) as [p [Find _]]; unfold pos8; rewrite (@table_pos64_found t _ _ Find); apply table_find_code,Find. Qed.
Theorem table_dom64_wAt t p : nb t<=p -> p<nb t+nw t -> dom64 t (wAt t p)=true /\ pos64 t (wAt t p)=p.
Proof.
  intros Lower Upper; pose proof (@table_find_wAt t p Upper) as Find; unfold dom64,pos64; rewrite Find; split; [apply Nat.leb_le,Lower|reflexivity].
Qed.
Theorem table_adjacent t a : dom64 t (tier1 a)=true -> dom64 t (AguaL.tier0 a)=true /\ pos64 t (tier1 a)=pos64 t (AguaL.tier0 a)+1.
Proof.
  intro Dom; pose proof (@table_pos64_bounds t (tier1 a) Dom) as [Lower Upper]; pose proof (@table_wAt_pos64 t (tier1 a) Dom) as At.
  destruct (layout_check_parts t) as [_ [_ [_ [_ Tier]]]].
  destruct (Tier (pos64 t (tier1 a)) Upper ltac:(rewrite At; reflexivity)) as [Before Prev].
  rewrite At in Prev; apply tierEq_eq in Prev; change (wAt t (pos64 t (tier1 a)-1)=AguaL.tier0 a) in Prev.
  destruct (@table_dom64_wAt t (pos64 t (tier1 a)-1) ltac:(lia) ltac:(lia)) as [Domain Position].
  rewrite Prev in Domain,Position; split; [exact Domain|lia].
Qed.
Theorem table_tier_domain t a value : dom64 t (tier1 a)=true -> dom64 t (AguaL.tierA a value)=true.
Proof.
  intro Dom; pose proof (proj1 (@table_adjacent t a Dom)) as Low; unfold AguaL.tierA; destruct (negb _); assumption.
Qed.
Theorem table_tier_layout t c a : tab c=projectTable t -> dom64 t (tier1 a)=true -> TierLayout (exprContext c) a.
Proof.
  intros Table Dom; pose proof (proj2 (@table_adjacent t a Dom)) as Adj; constructor.
  - change (tWordLength (tab c) (tier1 a)=(tWordLength (tab c) (AguaL.tier0 a)+8)%Z).
    rewrite Table; change (dlen t (pos64 t (tier1 a))=(dlen t (pos64 t (AguaL.tier0 a))+8)%Z).
    unfold dlen; rewrite Adj,Nat2Z.inj_add; lia.
  - change (tWordBase (tab c) (tier1 a)=(tWordBase (tab c) (AguaL.tier0 a)+8)%Z).
    rewrite Table; change (dbase t (pos64 t (tier1 a))=(dbase t (pos64 t (AguaL.tier0 a))+8)%Z).
    unfold dbase; rewrite Adj,Nat2Z.inj_add; lia.
  - change (tHalfLength (tab c) (tier1 a)=(tHalfLength (tab c) (AguaL.tier0 a)+8)%Z).
    rewrite Table; change (dlen32 t (pos64 t (tier1 a))=(dlen32 t (pos64 t (AguaL.tier0 a))+8)%Z).
    unfold dlen32; rewrite Adj,Nat2Z.inj_add; lia.
Qed.
Print Assumptions table_adjacent.
Print Assumptions table_tier_layout.
End AguaLTableFacts.
