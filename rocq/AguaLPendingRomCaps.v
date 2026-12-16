(** The fifteen-word inductive capability record contains three slices
    whose payloads are allocated separately. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage
  AguaLArenaPromotionList AguaLEnvPromoteCv AguaLEnvPromoteKeep AguaLEnvPromoteStores
  AguaLErecAllocMeaning AguaLErecInitializedPool AguaLEnvRec AguaLPendingDecode
  AguaLPendingDeclSafe AguaLPendingIndRec AguaLPendingRomCv
  AguaCheckerSourceProgram
  AguaCheckerSourcePart043.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLArenaPromotionList
  AguaLEnvPromoteCv AguaLEnvPromoteKeep AguaLErecAllocMeaning AguaLErecInitializedPool
  AguaLEnvRec AguaLPendingDecode AguaLPendingIndRec.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingRomCaps.

Lemma caps_code : lookup AguaCheckerSourceProgram "rci_caps" = Some AguaCheckerSourceFn1377.
Proof. reflexivity. Qed.

Local Opaque AguaCheckerSourceProgram W U add sub mul X64Words.eqb bound invoke run.

Local Ltac reduce_body H :=
  cbn [step evalC evalCmp evalE evalArgs evalBin bind setLocs setLoc setHeap
    locals localsInit nth Nat.eqb hd tl heap] in H.


Theorem caps old fuel src d s values t :
  Keep old (heap s) -> Room old d 15 ->
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel)
    "rci_caps" [src;d] s = Ok (values,t) ->
  Keep old (heap t).
Proof.
  intros Kept Space Call.
  destruct (@invoke_body _ _ _ _ _ _ _ _ caps_code Call) as (sig & last & Body & _ & Final).
  destruct fuel as [|k]; [discriminate|]. rewrite exec_unroll in Body.
  cbn [AguaCheckerSourceFn1377 body] in Body. reduce_body Body.
  rewrite invoke_from_run in Body. cbn [heap setHeap setLoc] in Body.
  destruct (run AguaCheckerSourceProgram k "rom_u64" [src] (heap s))
    as [[word0 m1]|err] eqn:Read1; reduce_body Body; [|discriminate].
  pose proof (AguaLPendingRomCv.stable_run old "rom_u64" _ _ _ _ _ eq_refl Kept Read1) as K1.
  destruct (bound d (words m1 (tier0 136))); reduce_body Body; [|discriminate].
  set (m2 := set64 m1 (tier0 136) d (hd (W 0) word0)) in Body.
  assert (K2 : Keep old m2) by
    (exact (AguaLEnvPromoteKeep.write old m1 d (hd (W 0) word0) K1 (proj1 Space))).
  rewrite invoke_from_run in Body. cbn [heap setHeap setLoc] in Body.
  destruct (run AguaCheckerSourceProgram k "rom_u64" [add src (W 8)] m2)
    as [[word1 m3]|err] eqn:Read3; reduce_body Body; [|discriminate].
  pose proof (AguaLPendingRomCv.stable_run old "rom_u64" _ _ _ _ _ eq_refl K2 Read3) as K3.
  destruct (bound (add d (W 2)) (words m3 (tier0 136))); reduce_body Body; [|discriminate].
  set (m4 := set64 m3 (tier0 136) (add d (W 2)) (hd (W 0) word1)) in Body.
  assert (K4 : Keep old m4) by
    (exact (AguaLEnvPromoteStores.write_after old m3 d 15 2 (hd (W 0) word1)
      K3 Space ltac:(lia) ltac:(lia))).
  rewrite invoke_from_run in Body. cbn [heap setHeap setLoc] in Body.
  destruct (run AguaCheckerSourceProgram k "rom_u64" [add src (W 16)] m4)
    as [[word2 m5]|err] eqn:Read5; reduce_body Body; [|discriminate].
  pose proof (AguaLPendingRomCv.stable_run old "rom_u64" _ _ _ _ _ eq_refl K4 Read5) as K5.
  destruct (bound (add d (W 3)) (words m5 (tier0 136))); reduce_body Body; [|discriminate].
  set (m6 := set64 m5 (tier0 136) (add d (W 3)) (hd (W 0) word2)) in Body.
  assert (K6 : Keep old m6) by
    (exact (AguaLEnvPromoteStores.write_after old m5 d 15 3 (hd (W 0) word2)
      K5 Space ltac:(lia) ltac:(lia))).
  rewrite invoke_from_run in Body. cbn [heap setHeap setLoc] in Body.
  destruct (run AguaCheckerSourceProgram k "rom_u64" [add src (W 24)] m6)
    as [[word3 m7]|err] eqn:Read7; reduce_body Body; [|discriminate].
  pose proof (AguaLPendingRomCv.stable_run old "rom_u64" _ _ _ _ _ eq_refl K6 Read7) as K7.
  destruct (bound (add d (W 4)) (words m7 (tier0 136))); reduce_body Body; [|discriminate].
  set (m8 := set64 m7 (tier0 136) (add d (W 4)) (hd (W 0) word3)) in Body.
  assert (K8 : Keep old m8) by
    (exact (AguaLEnvPromoteStores.write_after old m7 d 15 4 (hd (W 0) word3)
      K7 Space ltac:(lia) ltac:(lia))).
  rewrite invoke_from_run in Body. cbn [heap setHeap setLoc] in Body.
  destruct (run AguaCheckerSourceProgram k "rom_u64" [add src (W 32)] m8)
    as [[word4 m9]|err] eqn:Read9; reduce_body Body; [|discriminate].
  pose proof (AguaLPendingRomCv.stable_run old "rom_u64" _ _ _ _ _ eq_refl K8 Read9) as K9.
  destruct (bound (add d (W 5)) (words m9 (tier0 136))); reduce_body Body; [|discriminate].
  set (m10 := set64 m9 (tier0 136) (add d (W 5)) (hd (W 0) word4)) in Body.
  assert (K10 : Keep old m10) by
    (exact (AguaLEnvPromoteStores.write_after old m9 d 15 5 (hd (W 0) word4)
      K9 Space ltac:(lia) ltac:(lia))).
  rewrite invoke_from_run in Body. cbn [heap setHeap setLoc] in Body.
  destruct (run AguaCheckerSourceProgram k "rom_u64" [add src (W 40)] m10)
    as [[word5 m11]|err] eqn:Read11; reduce_body Body; [|discriminate].
  pose proof (AguaLPendingRomCv.stable_run old "rom_u64" _ _ _ _ _ eq_refl K10 Read11) as K11.
  destruct (bound (add d (W 6)) (words m11 (tier0 136))); reduce_body Body; [|discriminate].
  set (m12 := set64 m11 (tier0 136) (add d (W 6)) (hd (W 0) word5)) in Body.
  assert (K12 : Keep old m12) by
    (exact (AguaLEnvPromoteStores.write_after old m11 d 15 6 (hd (W 0) word5)
      K11 Space ltac:(lia) ltac:(lia))).
  rewrite invoke_from_run in Body. cbn [heap setHeap setLoc] in Body.
  destruct (run AguaCheckerSourceProgram k "rom_u64" [add src (W 48)] m12)
    as [[word6 m13]|err] eqn:Read13; reduce_body Body; [|discriminate].
  pose proof (AguaLPendingRomCv.stable_run old "rom_u64" _ _ _ _ _ eq_refl K12 Read13) as K13.
  destruct (bound (add d (W 12)) (words m13 (tier0 136))); reduce_body Body; [|discriminate].
  set (m14 := set64 m13 (tier0 136) (add d (W 12)) (hd (W 0) word6)) in Body.
  assert (K14 : Keep old m14) by
    (exact (AguaLEnvPromoteStores.write_after old m13 d 15 12 (hd (W 0) word6)
      K13 Space ltac:(lia) ltac:(lia))).
  rewrite invoke_from_run in Body. cbn [heap setHeap setLoc] in Body.
  destruct (run AguaCheckerSourceProgram k "rom_u64" [add src (W 56)] m14)
    as [[word7 m15]|err] eqn:Read15; reduce_body Body; [|discriminate].
  pose proof (AguaLPendingRomCv.stable_run old "rom_u64" _ _ _ _ _ eq_refl K14 Read15) as K15.
  destruct (bound (add d (W 7)) (words m15 (tier0 136))); reduce_body Body; [|discriminate].
  set (m16 := set64 m15 (tier0 136) (add d (W 7)) (hd (W 0) word7)) in Body.
  assert (K16 : Keep old m16) by
    (exact (AguaLEnvPromoteStores.write_after old m15 d 15 7 (hd (W 0) word7)
      K15 Space ltac:(lia) ltac:(lia))).
  rewrite invoke_from_run in Body. cbn [heap setHeap setLoc] in Body.
  destruct (run AguaCheckerSourceProgram k "rom_name" [add src (W 64)] m16)
    as [[ns m17]|err] eqn:Read17; reduce_body Body; [|discriminate].
  pose proof (AguaLPendingRomCv.stable_run old "rom_name" _ _ _ _ _ eq_refl K16 Read17) as K17.
  destruct (bound (add d (W 1)) (words m17 (tier0 136))); reduce_body Body; [|discriminate].
  set (m18 := set64 m17 (tier0 136) (add d (W 1)) (hd (W 0) ns)) in Body.
  assert (K18 : Keep old m18) by
    (exact (AguaLEnvPromoteStores.write_after old m17 d 15 1 (hd (W 0) ns)
      K17 Space ltac:(lia) ltac:(lia))).
  rewrite invoke_from_run in Body. cbn [heap setHeap setLoc] in Body.
  destruct (run AguaCheckerSourceProgram k "rci_name_sl" [hd (W 0) (tl ns);add d (W 10)] m18)
    as [[next0 m19]|err] eqn:Read19; reduce_body Body; [|discriminate].
  assert (Pair19 : Room old (add d (W 10)) 2)
    by (apply (AguaLEnvPromoteKeep.offset old d 15 10 2 Space); lia).
  pose proof (AguaLPendingRomCv.name_slice old k _ _ (State m18 (localsInit [])) _ _
    K18 Pair19 (from_run _ _ _ _ _ _ Read19)) as K19.
  rewrite invoke_from_run in Body. cbn [heap setHeap setLoc] in Body.
  destruct (run AguaCheckerSourceProgram k "rci_name_sl" [hd (W 0) next0;add d (W 13)] m19)
    as [[next1 m20]|err] eqn:Read20; reduce_body Body; [|discriminate].
  assert (Pair20 : Room old (add d (W 13)) 2)
    by (apply (AguaLEnvPromoteKeep.offset old d 15 13 2 Space); lia).
  pose proof (AguaLPendingRomCv.name_slice old k _ _ (State m19 (localsInit [])) _ _
    K19 Pair20 (from_run _ _ _ _ _ _ Read20)) as K20.
  rewrite invoke_from_run in Body. cbn [heap setHeap setLoc] in Body.
  destruct (run AguaCheckerSourceProgram k "rci_name_sl" [hd (W 0) next1;add d (W 8)] m20)
    as [[next2 m21]|err] eqn:Read21; reduce_body Body; [|discriminate].
  assert (Pair21 : Room old (add d (W 8)) 2)
    by (apply (AguaLEnvPromoteKeep.offset old d 15 8 2 Space); lia).
  pose proof (AguaLPendingRomCv.name_slice old k _ _ (State m20 (localsInit [])) _ _
    K20 Pair21 (from_run _ _ _ _ _ _ Read21)) as K21.
  injection Body as Signal StateEq. subst sig last t. exact K21.
Qed.
End AguaLPendingRomCaps.
Print Assumptions AguaLPendingRomCaps.caps.
