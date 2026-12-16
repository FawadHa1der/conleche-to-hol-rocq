(** Each successful array step must fit eleven contiguous destination words.
    The proof never converts a modular [11 * count] to an integer product. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage
  AguaLArenaPromotionList AguaLEnvPromoteCv AguaLEnvPromoteKeep AguaLEnvPromoteStores
  AguaLErecAllocMeaning AguaLErecInitializedPool AguaLEnvRec AguaLPendingDecode
  AguaLPendingDeclSafe AguaLPendingIndRec AguaLPendingRomCv AguaLPendingRuleRoom AguaLPendingRomVector
  AguaCheckerSourceProgram
  AguaCheckerSourcePart043.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLArenaPromotionList
  AguaLEnvPromoteCv AguaLEnvPromoteKeep AguaLErecAllocMeaning AguaLErecInitializedPool
  AguaLEnvRec AguaLPendingDecode AguaLPendingIndRec.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingRomRule.

Lemma rules_code : lookup AguaCheckerSourceProgram "rci_rules_to" = Some AguaCheckerSourceFn1385.
Proof. reflexivity. Qed.

Local Opaque AguaCheckerSourceProgram W U add sub mul X64Words.eqb bound invoke run.

Local Ltac reduce_body H :=
  cbn [step evalC evalCmp evalE evalArgs evalBin bind setLocs setLoc setHeap
    locals localsInit nth Nat.eqb hd tl heap] in H.


Lemma rule_kept old fuel src d s values t :
  Keep old (heap s) -> Z.of_nat (List.length old) <= U d ->
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel)
    "rci_rule" [src;d] s = Ok (values,t) ->
  Keep old (heap t).
Proof.
  intros Kept Lower Call.
  pose proof (AguaLPendingRuleRoom.room fuel src d s values t (proj1 Kept) Call) as Width.
  assert (Space : Room old d 11) by exact (conj Lower Width).
  destruct (@invoke_body _ _ _ _ _ _ _ _ AguaLPendingRuleRoom.rule_code Call)
    as (sig & last & Body & _ & Final).
  destruct fuel as [|k]; [discriminate|]. rewrite exec_unroll in Body.
  cbn [AguaCheckerSourceFn1384 body] in Body. reduce_body Body.
  rewrite invoke_from_run in Body. cbn [heap setHeap setLoc] in Body.
  destruct (run AguaCheckerSourceProgram k "rom_name" [src] (heap s))
    as [[ns m1]|err] eqn:Read1; reduce_body Body; [|discriminate].
  pose proof (AguaLPendingRomCv.stable_run old "rom_name" _ _ _ _ _ eq_refl Kept Read1) as K1.
  destruct (bound d (words m1 (tier0 136))); reduce_body Body; [|discriminate].
  set (m2 := set64 m1 (tier0 136) d (hd (W 0) ns)) in Body.
  assert (K2 : Keep old m2) by
    (exact (AguaLEnvPromoteKeep.write old m1 d (hd (W 0) ns) K1 (proj1 Space))).
  rewrite invoke_from_run in Body. cbn [heap setHeap setLoc] in Body.
  destruct (run AguaCheckerSourceProgram k "rom_u64" [(hd (W 0) (tl ns))] m2)
    as [[word0 m3]|err] eqn:Read3; reduce_body Body; [|discriminate].
  pose proof (AguaLPendingRomCv.stable_run old "rom_u64" _ _ _ _ _ eq_refl K2 Read3) as K3.
  destruct (bound (add d (W 1)) (words m3 (tier0 136))); reduce_body Body; [|discriminate].
  set (m4 := set64 m3 (tier0 136) (add d (W 1)) (hd (W 0) word0)) in Body.
  assert (K4 : Keep old m4) by
    (exact (AguaLEnvPromoteStores.write_after old m3 d 11 1 (hd (W 0) word0)
      K3 Space ltac:(lia) ltac:(lia))).
  rewrite invoke_from_run in Body. cbn [heap setHeap setLoc] in Body.
  destruct (run AguaCheckerSourceProgram k "rom_u64" [add (hd (W 0) (tl ns)) (W 8)] m4)
    as [[word1 m5]|err] eqn:Read5; reduce_body Body; [|discriminate].
  pose proof (AguaLPendingRomCv.stable_run old "rom_u64" _ _ _ _ _ eq_refl K4 Read5) as K5.
  destruct (bound (add d (W 2)) (words m5 (tier0 136))); reduce_body Body; [|discriminate].
  set (m6 := set64 m5 (tier0 136) (add d (W 2)) (hd (W 0) word1)) in Body.
  assert (K6 : Keep old m6) by
    (exact (AguaLEnvPromoteStores.write_after old m5 d 11 2 (hd (W 0) word1)
      K5 Space ltac:(lia) ltac:(lia))).
  rewrite invoke_from_run in Body. cbn [heap setHeap setLoc] in Body.
  destruct (run AguaCheckerSourceProgram k "rom_u64" [add (hd (W 0) (tl ns)) (W 16)] m6)
    as [[word2 m7]|err] eqn:Read7; reduce_body Body; [|discriminate].
  pose proof (AguaLPendingRomCv.stable_run old "rom_u64" _ _ _ _ _ eq_refl K6 Read7) as K7.
  destruct (bound (add d (W 9)) (words m7 (tier0 136))); reduce_body Body; [|discriminate].
  set (m8 := set64 m7 (tier0 136) (add d (W 9)) (hd (W 0) word2)) in Body.
  assert (K8 : Keep old m8) by
    (exact (AguaLEnvPromoteStores.write_after old m7 d 11 9 (hd (W 0) word2)
      K7 Space ltac:(lia) ltac:(lia))).
  rewrite invoke_from_run in Body. cbn [heap setHeap setLoc] in Body.
  destruct (run AguaCheckerSourceProgram k "rom_u64" [add (hd (W 0) (tl ns)) (W 24)] m8)
    as [[word3 m9]|err] eqn:Read9; reduce_body Body; [|discriminate].
  pose proof (AguaLPendingRomCv.stable_run old "rom_u64" _ _ _ _ _ eq_refl K8 Read9) as K9.
  destruct (bound (add d (W 10)) (words m9 (tier0 136))); reduce_body Body; [|discriminate].
  set (m10 := set64 m9 (tier0 136) (add d (W 10)) (hd (W 0) word3)) in Body.
  assert (K10 : Keep old m10) by
    (exact (AguaLEnvPromoteStores.write_after old m9 d 11 10 (hd (W 0) word3)
      K9 Space ltac:(lia) ltac:(lia))).
  rewrite invoke_from_run in Body. cbn [heap setHeap setLoc] in Body.
  destruct (run AguaCheckerSourceProgram k "rom_u64" [add (hd (W 0) (tl ns)) (W 32)] m10)
    as [[word4 m11]|err] eqn:Read11; reduce_body Body; [|discriminate].
  pose proof (AguaLPendingRomCv.stable_run old "rom_u64" _ _ _ _ _ eq_refl K10 Read11) as K11.
  destruct (bound (add d (W 3)) (words m11 (tier0 136))); reduce_body Body; [|discriminate].
  set (m12 := set64 m11 (tier0 136) (add d (W 3)) (hd (W 0) word4)) in Body.
  assert (K12 : Keep old m12) by
    (exact (AguaLEnvPromoteStores.write_after old m11 d 11 3 (hd (W 0) word4)
      K11 Space ltac:(lia) ltac:(lia))).
  destruct (bound (add d (W 4)) (words m12 (tier0 136))); reduce_body Body; [|discriminate].
  set (m13 := set64 m12 (tier0 136) (add d (W 4)) (W 0)) in Body.
  assert (K13 : Keep old m13) by
    (exact (AguaLEnvPromoteStores.write_after old m12 d 11 4 (W 0)
      K12 Space ltac:(lia) ltac:(lia))).
  destruct (bound (add d (W 5)) (words m13 (tier0 136))); reduce_body Body; [|discriminate].
  set (m14 := set64 m13 (tier0 136) (add d (W 5)) (W 0)) in Body.
  assert (K14 : Keep old m14) by
    (exact (AguaLEnvPromoteStores.write_after old m13 d 11 5 (W 0)
      K13 Space ltac:(lia) ltac:(lia))).
  destruct (bound (add d (W 6)) (words m14 (tier0 136))); reduce_body Body; [|discriminate].
  set (m15 := set64 m14 (tier0 136) (add d (W 6)) (W 0)) in Body.
  assert (K15 : Keep old m15) by
    (exact (AguaLEnvPromoteStores.write_after old m14 d 11 6 (W 0)
      K14 Space ltac:(lia) ltac:(lia))).
  destruct (bound (add d (W 7)) (words m15 (tier0 136))); reduce_body Body; [|discriminate].
  set (m16 := set64 m15 (tier0 136) (add d (W 7)) (W 0)) in Body.
  assert (K16 : Keep old m16) by
    (exact (AguaLEnvPromoteStores.write_after old m15 d 11 7 (W 0)
      K15 Space ltac:(lia) ltac:(lia))).
  destruct (X64Words.eqb (hd (W 0) word4) (W 1)); reduce_body Body.
  - rewrite invoke_from_run in Body. cbn [heap setHeap setLoc] in Body.
    destruct (run AguaCheckerSourceProgram k "rom_u64" [(add (hd (W 0) (tl ns)) (W 40))] m16)
      as [[count0 m17]|err] eqn:Read17; reduce_body Body; [|discriminate].
    pose proof (AguaLPendingRomCv.stable_run old "rom_u64" _ _ _ _ _ eq_refl K16 Read17) as K17.
    rewrite invoke_from_run in Body. cbn [heap setHeap setLoc] in Body.
    destruct (run AguaCheckerSourceProgram k "erec_alloc" [(hd (W 0) count0)] m17)
      as [[base0 m18]|err] eqn:Read18; reduce_body Body; [|discriminate].
    destruct (fresh old k _ _ _ _ K17 Read18) as [K18 [Array0 _]].
    destruct (bound (add d (W 4)) (words m18 (tier0 136))); reduce_body Body; [|discriminate].
    set (m19 := set64 m18 (tier0 136) (add d (W 4)) (hd (W 0) base0)) in Body.
    assert (K19 : Keep old m19) by
      (exact (AguaLEnvPromoteStores.write_after old m18 d 11 4 (hd (W 0) base0)
        K18 Space ltac:(lia) ltac:(lia))).
    destruct (bound (add d (W 5)) (words m19 (tier0 136))); reduce_body Body; [|discriminate].
    set (m20 := set64 m19 (tier0 136) (add d (W 5)) (hd (W 0) count0)) in Body.
    assert (K20 : Keep old m20) by
      (exact (AguaLEnvPromoteStores.write_after old m19 d 11 5 (hd (W 0) count0)
        K19 Space ltac:(lia) ltac:(lia))).
    rewrite invoke_from_run in Body. cbn [heap setHeap setLoc] in Body.
    destruct (run AguaCheckerSourceProgram k "rci_lvls_to" [add (add (hd (W 0) (tl ns)) (W 40)) (W 8);(hd (W 0) base0);(hd (W 0) count0)] m20)
      as [[levels m21]|err] eqn:Read21; reduce_body Body; [|discriminate].
    pose proof (AguaLPendingRomVector.levels old k _ _ _ _ _ _ K20 Array0 Read21) as K21.
    rewrite invoke_from_run in Body. cbn [heap setHeap setLoc] in Body.
    destruct (run AguaCheckerSourceProgram k "rom_u64" [(hd (W 0) levels)] m21)
      as [[count1 m22]|err] eqn:Read22; reduce_body Body; [|discriminate].
    pose proof (AguaLPendingRomCv.stable_run old "rom_u64" _ _ _ _ _ eq_refl K21 Read22) as K22.
    rewrite invoke_from_run in Body. cbn [heap setHeap setLoc] in Body.
    destruct (run AguaCheckerSourceProgram k "erec_alloc" [(hd (W 0) count1)] m22)
      as [[base1 m23]|err] eqn:Read23; reduce_body Body; [|discriminate].
    destruct (fresh old k _ _ _ _ K22 Read23) as [K23 [Array1 _]].
    destruct (bound (add d (W 6)) (words m23 (tier0 136))); reduce_body Body; [|discriminate].
    set (m24 := set64 m23 (tier0 136) (add d (W 6)) (hd (W 0) base1)) in Body.
    assert (K24 : Keep old m24) by
      (exact (AguaLEnvPromoteStores.write_after old m23 d 11 6 (hd (W 0) base1)
        K23 Space ltac:(lia) ltac:(lia))).
    destruct (bound (add d (W 7)) (words m24 (tier0 136))); reduce_body Body; [|discriminate].
    set (m25 := set64 m24 (tier0 136) (add d (W 7)) (hd (W 0) count1)) in Body.
    assert (K25 : Keep old m25) by
      (exact (AguaLEnvPromoteStores.write_after old m24 d 11 7 (hd (W 0) count1)
        K24 Space ltac:(lia) ltac:(lia))).
    rewrite invoke_from_run in Body. cbn [heap setHeap setLoc] in Body.
    destruct (run AguaCheckerSourceProgram k "rom_exprs_to" [add (hd (W 0) levels) (W 8);(hd (W 0) base1);(hd (W 0) count1)] m25)
      as [[exprs m26]|err] eqn:Read26; reduce_body Body; [|discriminate].
    pose proof (AguaLPendingRomVector.expressions old k _ _ _ _ _ _ K25 Array1 Read26) as K26.
    rewrite invoke_from_run in Body. cbn [heap setHeap setLoc] in Body.
    destruct (run AguaCheckerSourceProgram k "rom_expr" [hd (W 0) exprs] m26)
      as [[expr m27]|err] eqn:Read27; reduce_body Body; [|discriminate].
    pose proof (AguaLPendingRomCv.stable_run old "rom_expr" _ _ _ _ _ eq_refl K26 Read27) as K27.
    destruct (bound (add d (W 8)) (words m27 (tier0 136))); reduce_body Body; [|discriminate].
    set (m28 := set64 m27 (tier0 136) (add d (W 8)) (hd (W 0) expr)) in Body.
    assert (K28 : Keep old m28) by
      (exact (AguaLEnvPromoteStores.write_after old m27 d 11 8 (hd (W 0) expr)
        K27 Space ltac:(lia) ltac:(lia))).
    injection Body as Signal StateEq. subst sig last t. exact K28.
  - rewrite invoke_from_run in Body. cbn [heap setHeap setLoc] in Body.
    destruct (run AguaCheckerSourceProgram k "rom_expr" [(add (hd (W 0) (tl ns)) (W 40))] m16)
      as [[expr m17]|err] eqn:Read17; reduce_body Body; [|discriminate].
    pose proof (AguaLPendingRomCv.stable_run old "rom_expr" _ _ _ _ _ eq_refl K16 Read17) as K17.
    destruct (bound (add d (W 8)) (words m17 (tier0 136))); reduce_body Body; [|discriminate].
    set (m18 := set64 m17 (tier0 136) (add d (W 8)) (hd (W 0) expr)) in Body.
    assert (K18 : Keep old m18) by
      (exact (AguaLEnvPromoteStores.write_after old m17 d 11 8 (hd (W 0) expr)
        K17 Space ltac:(lia) ltac:(lia))).
    injection Body as Signal StateEq. subst sig last t. exact K18.
Qed.

Theorem rules_kept old fuel src d n s values t :
  Keep old (heap s) -> Z.of_nat (List.length old) <= U d ->
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel)
    "rci_rules_to" [src;d;n] s = Ok (values,t) ->
  Keep old (heap t).
Proof.
  revert src d n s values t.
  induction fuel as [|k IH]; intros src d n s values t Kept Lower Run;
    destruct (@invoke_body _ _ _ _ _ _ _ _ rules_code Run)
      as (sig & last & Body & _ & Final); [discriminate|].
  subst t. cbn [heap]. rewrite exec_unroll in Body.
  cbn [AguaCheckerSourceFn1385 body] in Body. reduce_body Body.
  destruct (X64Words.eqb n (W 0)); reduce_body Body.
  - injection Body as Signal StateEq. subst sig last. exact Kept.
  - rewrite invoke_from_run in Body. cbn [heap] in Body.
    destruct (run AguaCheckerSourceProgram k "rci_rule" [src;d] (heap s))
      as [[rs after]|err] eqn:Read; reduce_body Body; [|discriminate].
    pose proof (from_run _ _ _ _ _ _ Read) as One.
    pose proof (rule_kept old k src d (State (heap s) (localsInit [])) _ _ Kept Lower One) as K.
    pose proof (AguaLPendingRuleRoom.room k src d (State (heap s) (localsInit [])) _ _
      (proj1 Kept) One) as Width.
    assert (Later : Z.of_nat (List.length old) <= U (add d (W 11))).
    { exact (proj1 (AguaLEnvPromoteKeep.offset old d 11 11 0
        (conj Lower Width) ltac:(lia) ltac:(lia) ltac:(lia))). }
    rewrite invoke_from_run in Body. cbn [heap setLoc] in Body.
    destruct (run AguaCheckerSourceProgram k "rci_rules_to"
      [hd (W 0) rs;add d (W 11);sub n (W 1)] after)
      as [[out next]|err] eqn:Tail; reduce_body Body; [|discriminate].
    injection Body as Signal StateEq. subst sig last.
    exact (IH (hd (W 0) rs) (add d (W 11)) (sub n (W 1))
      (State after (localsInit [])) _ _ K Later (from_run _ _ _ _ _ _ Tail)).
Qed.
End AguaLPendingRomRule.
Print Assumptions AguaLPendingRomRule.rule_kept.
Print Assumptions AguaLPendingRomRule.rules_kept.
