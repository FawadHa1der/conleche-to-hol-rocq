(** Generated packed 32-bit tier reads, including the constant-tier fast path. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Hoare X64RegFrame AguaL AguaLCompileExpr
  AguaLCompilerLoad AguaLCompilerRead AguaLArrayMemory AguaLHeapView AguaLTier AguaLExprFacts
  AguaLGen AguaLGenObserve AguaLGenContract AguaLGenNarrow AguaLGenTierPrefix AguaLGenTierWord AguaLGenArray.
Import ListNotations X64Words X64 X64Hoare X64RegFrame AguaLCompileExpr
  AguaLCompilerLoad AguaLCompilerRead AguaLArrayMemory AguaLHeapView AguaLTier AguaLExprFacts
  AguaLGen AguaLGenObserve AguaLGenContract AguaLGenNarrow AguaLGenTierPrefix AguaLGenTierWord AguaLGenArray.
Open Scope Z_scope.
Set Implicit Arguments.
Module AguaLGenTierPacked.
Definition packedDynamic c a tier i dst fr :=
  let ctx:=core c in if isT ctx tier then
    genLd32 ctx (tdesc RSI (halvesLength ctx (AguaL.tier0 a))) (tdesc RSI (wordsBase ctx (AguaL.tier0 a)))
      (checkPacked c a tier i (2*minimumTier c a)%nat) i (gen c i) dst fr
  else match fr with
    | temp::rest=>obind (gen c tier temp rest) (fun ct=>option_map (fun body=>ct++tierDesc temp++body)
      (genLd32 ctx (tdesc temp (halvesLength ctx (AguaL.tier0 a))) (tdesc temp (wordsBase ctx (AguaL.tier0 a)))
        (checkPacked c a tier i (2*minimumTier c a)%nat) i (gen c i) dst rest))
    | []=>None end.
Lemma packed_dynamic_code c a tier i dst fr : (forall v,tier<>AguaL.Const v) ->
  gen c (AguaL.Ld32T a tier i) dst fr=packedDynamic c a tier i dst fr.
Proof.
  intro NC; cbn [gen]; unfold packedDynamic; destruct (isT (core c) tier); [reflexivity|].
  destruct tier; try reflexivity; exfalso; eapply NC; reflexivity.
Qed.
Theorem gen_packed_dynamic_correct c w l a tier i : TierLayout (core c) a ->
  (forall v,tier<>AguaL.Const v) ->
  Correct c w l tier -> Correct c w l i -> Correct c w l (AguaL.Ld32T a tier i).
Proof.
  intros Layout NC IHT IHI dst fr d value code G E P; cbn [AguaL.evalE] in E.
  destruct (AguaL.evalE tier l) as [u|err] eqn:ET; [|discriminate].
  cbn [AguaL.bind] in E; destruct (AguaL.evalE i l) as [j|err] eqn:EI; [|discriminate].
  cbn [AguaL.bind] in E; unfold AguaL.ld32,AguaL.checked in E.
  destruct (AguaL.getZ (AguaL.words (AguaL.heap l) (AguaL.tierA a u)) (U j/2)) as [v|] eqn:Read; [|discriminate].
  cbn [AguaL.bind] in E; inversion E; subst value.
  destruct (pre_source P) as [FT [FI Array]]; destruct (pre_registers P) as [ST SI].
  unfold SelectedFacts in Array; rewrite ET in Array.
  destruct Array as [Fit Len Half Base Data]. pose proof (@getZ_bound word _ _ _ Read) as Bound.
  assert (Length : 0<=2*Z.of_nat (List.length (AguaL.words (AguaL.heap l) (AguaL.tierA a u)))<wordModulus)
    by (unfold wordModulus in *; lia).
  assert (IndexBound : U j<2*Z.of_nat (List.length (AguaL.words (AguaL.heap l) (AguaL.tierA a u)))).
  { pose proof (Z.div_mod (U j) 2 ltac:(lia)); pose proof (Z.mod_pos_bound (U j) 2 ltac:(lia)); lia. }
  assert (Payload : load 4 (dmem d) (readAddress Read32 (wordBase w (AguaL.tierA a u)) j)=Some (U (AguaL.half32 v j))).
  { eapply packed_word_read; eauto. }
  rewrite packed_dynamic_code in G by exact NC; unfold packedDynamic in G; destruct (isT (core c) tier) eqn:Cached.
  - assert (Mask : regs d RSI=tierBit u) by (eapply cachedTier_use; [exact (pre_tier P)|exact Cached|exact ET]).
    assert (Free : ~allowed dst fr RSI) by (eapply cached_pool_free; [exact P|exact Cached]).
    eapply genLd32_correct;
      [exact IHI|exact EI|exact P|exact FI|exact SI|apply tdesc_free; [exact (pre_table_reg P)|exact Free]|
       apply tdesc_free; [exact (pre_table_reg P)|exact Free]| |exact Length|exact IndexBound| |exact Payload|exact G].
    + rewrite (@tdesc_half_length (core c) a d RSI u Layout Mask); exact Half.
    + rewrite (@tdesc_word_base (core c) a d RSI u Layout Mask); exact Base.
  - destruct fr as [|temp rest]; [discriminate|].
    destruct (gen c tier temp rest) as [ct|] eqn:GT; [|discriminate].
    destruct (genLd32 (core c) (tdesc temp (halvesLength (core c) (AguaL.tier0 a)))
      (tdesc temp (wordsBase (core c) (AguaL.tier0 a)))
      (checkPacked c a tier i (2*minimumTier c a)%nat) i (gen c i) dst rest) as [body|] eqn:Body; [|discriminate].
    cbn [obind option_map] in G; inversion G; subst code.
    eapply computed_tier_correct; [exact IHT|exact ET|exact GT|exact P|exact FT|exact ST|].
    intros dm Root Mask; pose proof (pre_drop_scratch P Root) as PM.
    destruct (pre_source PM) as [_ [FIM ArrayM]]; destruct (pre_registers PM) as [_ SIM].
    unfold SelectedFacts in ArrayM; rewrite ET in ArrayM.
    assert (Free : ~allowed dst rest temp) by (apply drop_pool_free; exact (pre_distinct P)).
    eapply genLd32_correct;
      [exact IHI|exact EI|exact PM|exact FIM|exact SIM|apply tdesc_free; [exact (pre_table_reg PM)|exact Free]|
       apply tdesc_free; [exact (pre_table_reg PM)|exact Free]| |exact Length|exact IndexBound| | |exact Body].
    + rewrite (@tdesc_half_length (core c) a dm temp u Layout Mask); exact (halfLengthReads ArrayM).
    + rewrite (@tdesc_word_base (core c) a dm temp u Layout Mask); exact (wordBaseReads ArrayM).
    + rewrite (rf_memory Root); exact Payload.
Qed.
Theorem gen_packed_constant_correct c w l a u i : Correct c w l i ->
  Correct c w l (AguaL.Ld32T a (AguaL.Const u) i).
Proof.
  intros IH dst fr d value code G E P; cbn [AguaL.evalE AguaL.bind] in E.
  destruct (AguaL.evalE i l) as [j|err] eqn:EI; [|discriminate].
  cbn [AguaL.bind] in E; unfold AguaL.ld32,AguaL.checked in E.
  destruct (AguaL.getZ (AguaL.words (AguaL.heap l) (AguaL.tierA a u)) (U j/2)) as [v|] eqn:Read; [|discriminate].
  cbn [AguaL.bind] in E; inversion E; subst value.
  destruct (pre_source P) as [_ [FI Array]]; destruct (pre_registers P) as [_ SI].
  change (WordFacts (core c) w l d (AguaL.tierA a u)) in Array.
  destruct Array as [Fit Len Half Base Data]. pose proof (@getZ_bound word _ _ _ Read) as Bound.
  assert (Length : 0<=2*Z.of_nat (List.length (AguaL.words (AguaL.heap l) (AguaL.tierA a u)))<wordModulus)
    by (unfold wordModulus in *; lia).
  assert (IndexBound : U j<2*Z.of_nat (List.length (AguaL.words (AguaL.heap l) (AguaL.tierA a u)))).
  { pose proof (Z.div_mod (U j) 2 ltac:(lia)); pose proof (Z.mod_pos_bound (U j) 2 ltac:(lia)); lia. }
  eapply genLd32_correct;
    [exact IH|exact EI|exact P|exact FI|exact SI|apply slot_table_free; exact (pre_table_reg P)|
     apply slot_table_free; exact (pre_table_reg P)|exact Half|exact Length|exact IndexBound|exact Base| |exact G].
  eapply packed_word_read; eauto.
Qed.
Theorem gen_packed_correct c w l a tier i :
  (if isT (core c) tier then TierLayout (core c) a else match tier with AguaL.Const _=>True | _=>TierLayout (core c) a end) ->
  Correct c w l tier -> Correct c w l i -> Correct c w l (AguaL.Ld32T a tier i).
Proof.
  destruct tier.
  { intros Layout IHT IHI; apply gen_packed_constant_correct,IHI. }
  all: intros Layout IHT IHI; eapply gen_packed_dynamic_correct;
    [|discriminate|exact IHT|exact IHI].
  all: cbn [isT] in Layout.
  all: try match type of Layout with (if ?test then _ else _) => destruct test end.
  all: exact Layout.
Qed.
Print Assumptions gen_packed_correct.
End AguaLGenTierPacked.
