(** Complete packed 32-bit store suffix: cached, constant, and loaded simple
    tier paths, with the same layout alternatives as upstream tier32Ok. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Hoare X64RegFrame X64FullFrame X64ExitHoare
  AguaL AguaLCompilerLeaf AguaLOperands AguaLLeafObservation AguaLTemps AguaLCompileExpr AguaLCompilerRead
  AguaLArrayMemory AguaLHeapView AguaLTier AguaLGenObserve AguaLGenContract
  AguaLCompileContext AguaLCompileStmt AguaLStoreSuffix AguaLByteCommand AguaLTierStorePrefix.
Import ListNotations X64Words X64 X64Hoare X64RegFrame X64FullFrame X64ExitHoare
  AguaLCompilerLeaf AguaLOperands AguaLLeafObservation AguaLTemps AguaLCompileExpr AguaLCompilerRead
  AguaLArrayMemory AguaLHeapView AguaLTier AguaLGenObserve AguaLGenContract
  AguaLCompileContext AguaLCompileStmt AguaLStoreSuffix AguaLByteCommand AguaLTierStorePrefix.
Open Scope Z_scope.
Set Implicit Arguments.
Module AguaLPackedStoreSuffix.
Definition PackedLayout ctx a tier := if isT ctx tier then TierLayout ctx a else
  match tier with AguaL.Const _=>True|_=>TierLayout ctx a end.
Definition packedStoreBody c a r := st32Code (tdesc r (tHalfLength (tab c) (AguaL.tier0 a)))
  (tdesc r (tWordBase (tab c) (AguaL.tier0 a))).
Definition packedStoreTail c a tier := if isT (exprContext c) tier then packedStoreBody c a RSI else
  match tier with AguaL.Const u=>st32Code (slot R15 (tHalfLength (tab c) (AguaL.tierA a u)))
    (slot R15 (tWordBase (tab c) (AguaL.tierA a u)))
  | _=>loadTier c tier++tierDesc RCX++packedStoreBody c a RCX end.
Lemma compilePackedStore_factor c a tier i e : compilePackedStore c a tier i e=evalStore c i e++packedStoreTail c a tier.
Proof. reflexivity. Qed.
Lemma packed_index_bound (xs : list word) j : U j<2*Z.of_nat (List.length xs) -> 0<=U j/2<Z.of_nat (List.length xs).
Proof. intros Bound; pose proof (U_range j); split; [apply Z.div_pos; lia|apply Z.div_lt_upper_bound; lia]. Qed.
Theorem packed_store_observed c w l a d ln bs : WordFacts (exprContext c) w l d a ->
  addr d ln=descriptor d (halvesLength (exprContext c) a) -> addr d bs=descriptor d (wordsBase (exprContext c) a) ->
  U (regs d RAX)<2*Z.of_nat (List.length (AguaL.words (AguaL.heap l) a)) ->
  Triple (st32Code ln bs) (fun t=>t=d) (fun t=>StoreOutcome PackedStore (wordBase w a) d t).
Proof.
  intros Words Len Base Bound.
  destruct (getZ_exists_bound (AguaL.words (AguaL.heap l) a) (i:=U (regs d RAX)/2) (@packed_index_bound (AguaL.words (AguaL.heap l) a) (regs d RAX) Bound)) as [old Old].
  eapply checkedStore_correct with (k:=PackedStore) (n:=2*Z.of_nat (List.length (AguaL.words (AguaL.heap l) a)));
    [rewrite Len; exact (halfLengthReads Words)|pose proof (wordLengthFits Words); unfold wordModulus in *; lia|
     exact Bound|rewrite Base; exact (wordBaseReads Words)|].
  pose proof (@packed_word_read (dmem d) (AguaL.words (AguaL.heap l) a) (wordBase w a) (regs d RAX) old (wordContents Words) Old) as Read.
  change (load 4 (dmem d) (W (U (wordBase w a)+4*U (regs d RAX)+0))=Some (U (AguaL.half32 old (regs d RAX)))) in Read.
  rewrite Z.add_0_r in Read; exact Read.
Qed.
Theorem packed_store_observed_error c w l a d ln bs : WordFacts (exprContext c) w l d a ->
  addr d ln=descriptor d (halvesLength (exprContext c) a) ->
  2*Z.of_nat (List.length (AguaL.words (AguaL.heap l) a))<=U (regs d RAX) ->
  Exits (st32Code ln bs) "ca_error"%string (fun t=>t=d).
Proof.
  intros Words Len Bound; eapply checkedStore_error with (k:=PackedStore) (n:=2*Z.of_nat (List.length (AguaL.words (AguaL.heap l) a)));
    [rewrite Len; exact (halfLengthReads Words)|pose proof (wordLengthFits Words); unfold wordModulus in *; lia|exact Bound].
Qed.
Lemma store_outcome_frame k bp d mid t : RegFrame (oneReg RCX) d mid -> StoreOutcome k bp mid t -> StoreOutcome k bp d t.
Proof.
  intros F Store; assert (AX : regs mid RAX=regs d RAX) by (apply (rf_regs F); unfold oneReg; discriminate).
  assert (DX : regs mid RDX=regs d RDX) by (apply (rf_regs F); unfold oneReg; discriminate).
  constructor.
  - rewrite <-AX; eapply full_trans_same; [apply full_from_register; exact F|exact (stored_frame Store)].
  - rewrite (stored_contents Store),(rf_memory F),AX,DX; reflexivity.
  - exact (stored_base Store).
Qed.
Theorem packed_computed_correct c w l a tier d u :
  WordFacts (exprContext c) w l d (AguaL.tierA a u) -> TierLayout (exprContext c) a ->
  isSimple tier=true -> Ready (leafContext (exprContext c)) tier d u ->
  U (regs d RAX)<2*Z.of_nat (List.length (AguaL.words (AguaL.heap l) (AguaL.tierA a u))) ->
  Triple (loadTier c tier++tierDesc RCX++packedStoreBody c a RCX) (fun t=>t=d)
    (fun t=>StoreOutcome PackedStore (wordBase w (AguaL.tierA a u)) d t).
Proof.
  intros Words Layout Simple Ready Bound; rewrite app_assoc; eapply triple_bind;
    [exact (@loadTier_mask_correct c tier d u Simple Ready)|].
  intros mid V; eapply triple_weaken with (Q:=fun t=>StoreOutcome PackedStore (wordBase w (AguaL.tierA a u)) mid t);
    [intros t Eq; exact Eq|intros out Store; eapply store_outcome_frame; [exact (rv_frame V)|exact Store]|].
  unfold packedStoreBody; eapply packed_store_observed with (a:=AguaL.tierA a u).
  - eapply wordFacts_regFrame; [exact (rv_frame V)|unfold oneReg; discriminate|exact Words].
  - apply (@tdesc_half_length (exprContext c) a mid RCX u Layout (rv_value V)).
  - apply (@tdesc_word_base (exprContext c) a mid RCX u Layout (rv_value V)).
  - rewrite (rf_regs (rv_frame V) RAX ltac:(unfold oneReg; discriminate)); exact Bound.
Qed.
Theorem packed_tail_correct c w l a tier d u :
  WordFacts (exprContext c) w l d (AguaL.tierA a u) -> PackedLayout (exprContext c) a tier ->
  isSimple tier=true -> Ready (leafContext (exprContext c)) tier d u ->
  CachedTier (exprContext c) l d -> AguaL.evalE tier l=AguaL.Ok u ->
  U (regs d RAX)<2*Z.of_nat (List.length (AguaL.words (AguaL.heap l) (AguaL.tierA a u))) ->
  Triple (packedStoreTail c a tier) (fun t=>t=d) (fun t=>StoreOutcome PackedStore (wordBase w (AguaL.tierA a u)) d t).
Proof.
  intros Words Layout Simple Ready Cache ET Bound; unfold packedStoreTail,PackedLayout in *;
    destruct (isT (exprContext c) tier) eqn:Cached.
  - assert (Mask : regs d RSI=tierBit u) by (eapply cachedTier_use; eauto).
    unfold packedStoreBody; eapply packed_store_observed with (a:=AguaL.tierA a u); [exact Words|
      apply (@tdesc_half_length (exprContext c) a d RSI u Layout Mask)|
      apply (@tdesc_word_base (exprContext c) a d RSI u Layout Mask)|exact Bound].
  - destruct tier.
    { cbn [AguaL.evalE] in ET; inversion ET; subst u; eapply packed_store_observed; [exact Words|reflexivity|reflexivity|exact Bound]. }
    all: eapply packed_computed_correct; [exact Words|exact Layout|exact Simple|exact Ready|exact Bound].
Qed.
Theorem packed_computed_error c w l a tier d u :
  WordFacts (exprContext c) w l d (AguaL.tierA a u) -> TierLayout (exprContext c) a ->
  isSimple tier=true -> Ready (leafContext (exprContext c)) tier d u ->
  2*Z.of_nat (List.length (AguaL.words (AguaL.heap l) (AguaL.tierA a u)))<=U (regs d RAX) ->
  Exits (loadTier c tier++tierDesc RCX++packedStoreBody c a RCX) "ca_error"%string (fun t=>t=d).
Proof.
  intros Words Layout Simple Ready Bound; rewrite app_assoc; eapply exits_prefix;
    [exact (@loadTier_mask_correct c tier d u Simple Ready)|].
  intros mid V; unfold packedStoreBody; eapply packed_store_observed_error with (a:=AguaL.tierA a u).
  - eapply wordFacts_regFrame; [exact (rv_frame V)|unfold oneReg; discriminate|exact Words].
  - apply (@tdesc_half_length (exprContext c) a mid RCX u Layout (rv_value V)).
  - rewrite (rf_regs (rv_frame V) RAX ltac:(unfold oneReg; discriminate)); exact Bound.
Qed.
Theorem packed_tail_error c w l a tier d u :
  WordFacts (exprContext c) w l d (AguaL.tierA a u) -> PackedLayout (exprContext c) a tier ->
  isSimple tier=true -> Ready (leafContext (exprContext c)) tier d u ->
  CachedTier (exprContext c) l d -> AguaL.evalE tier l=AguaL.Ok u ->
  2*Z.of_nat (List.length (AguaL.words (AguaL.heap l) (AguaL.tierA a u)))<=U (regs d RAX) ->
  Exits (packedStoreTail c a tier) "ca_error"%string (fun t=>t=d).
Proof.
  intros Words Layout Simple Ready Cache ET Bound; unfold packedStoreTail,PackedLayout in *;
    destruct (isT (exprContext c) tier) eqn:Cached.
  - assert (Mask : regs d RSI=tierBit u) by (eapply cachedTier_use; eauto).
    unfold packedStoreBody; eapply packed_store_observed_error with (a:=AguaL.tierA a u); [exact Words|
      apply (@tdesc_half_length (exprContext c) a d RSI u Layout Mask)|exact Bound].
  - destruct tier.
    { cbn [AguaL.evalE] in ET; inversion ET; subst u; eapply packed_store_observed_error; [exact Words|reflexivity|exact Bound]. }
    all: eapply packed_computed_error; [exact Words|exact Layout|exact Simple|exact Ready|exact Bound].
Qed.
Print Assumptions packed_tail_correct.
Print Assumptions packed_tail_error.
End AguaLPackedStoreSuffix.
