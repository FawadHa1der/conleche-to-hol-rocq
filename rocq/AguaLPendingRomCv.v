(** A ROM constant header is written into four freshly allocated
    words. The level-name slice is allocated separately. All writes
    stay beyond the EREC prefix predating the header. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage
  AguaLArenaPromotionList AguaLEnvPromoteCv AguaLEnvPromoteKeep AguaLEnvPromoteStores
  AguaLErecAllocMeaning AguaLErecInitializedPool AguaLEnvRec AguaLPendingDecode
  AguaLPendingDeclSafe AguaLPendingIndRec AguaCheckerSourceProgram
  AguaCheckerSourcePart043 AguaCheckerSourcePart045.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLArenaPromotionList
  AguaLEnvPromoteCv AguaLEnvPromoteKeep AguaLErecAllocMeaning AguaLErecInitializedPool
  AguaLEnvRec AguaLPendingDecode AguaLPendingIndRec.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingRomCv.

Lemma names_code : lookup AguaCheckerSourceProgram "rci_names_to" = Some AguaCheckerSourceFn1383.
Proof. reflexivity. Qed.
Lemma slice_code : lookup AguaCheckerSourceProgram "rci_name_sl" = Some AguaCheckerSourceFn1382.
Proof. reflexivity. Qed.
Lemma header_code : lookup AguaCheckerSourceProgram "rci_cv" = Some AguaCheckerSourceFn1379.
Proof. reflexivity. Qed.
Lemma cv_code : lookup AguaCheckerSourceProgram "rom_cv" = Some AguaCheckerSourceFn1442.
Proof. reflexivity. Qed.

Local Opaque AguaCheckerSourceProgram W U add sub X64Words.eqb bound invoke run.

Local Ltac reduce_body H :=
  cbn [step evalC evalCmp evalE evalArgs evalBin bind setLocs setLoc setHeap
    locals localsInit nth Nat.eqb hd tl heap] in H.

Lemma stable_run old name k args m values t :
  AguaLPendingDeclSafe.stable name = true ->
  Keep old m -> run AguaCheckerSourceProgram k name args m = Ok (values,t) -> Keep old t.
Proof.
  intros Safe [Size Ext] Run. pose proof (from_run _ _ _ _ _ _ Run) as Call.
  split; [exact (call_pool _ _ _ _ _ _ _ Call Size)|].
  pose proof (AguaLPendingDeclSafe.stable_pool _ _ _ _ _ _ Safe Call) as Same.
  change (erecP t = erecP m) in Same. change (ArrExt old (erecP t)). rewrite Same. exact Ext.
Qed.

Lemma names old fuel src d n s values t :
  Keep old (heap s) -> Room old d (U n) ->
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel)
    "rci_names_to" [src;d;n] s = Ok (values,t) ->
  Keep old (heap t).
Proof.
  revert src d n s values t.
  induction fuel as [|k IH]; intros src d n s values t Kept Space Run;
    destruct (@invoke_body _ _ _ _ _ _ _ _ names_code Run)
      as (sig & last & Body & _ & Final); [discriminate|].
  subst t. cbn [heap]. rewrite exec_unroll in Body.
  cbn [AguaCheckerSourceFn1383 body] in Body. reduce_body Body.
  destruct (X64Words.eqb n (W 0)) eqn:Empty; reduce_body Body.
  - injection Body as Signal StateEq. subst sig last. exact Kept.
  - rewrite invoke_from_run in Body. cbn [heap] in Body.
    destruct (run AguaCheckerSourceProgram k "rom_name" [src] (heap s))
      as [[rs after]|err] eqn:Read; reduce_body Body; [|discriminate].
    pose proof (stable_run old "rom_name" _ _ _ _ _ eq_refl Kept Read) as K.
    destruct (bound d (words after (tier0 136))); reduce_body Body; [|discriminate].
    rewrite invoke_from_run in Body. cbn [heap setHeap setLoc] in Body.
    set (middle := set64 after (tier0 136) d (hd (W 0) rs)) in *.
    destruct (run AguaCheckerSourceProgram k "rci_names_to"
      [hd (W 0) (tl rs);add d (W 1);sub n (W 1)] middle)
      as [[out next]|err] eqn:Tail; reduce_body Body; [|discriminate].
    injection Body as Signal StateEq. subst sig last.
    assert (Prefix : Keep old middle) by
      (exact (AguaLEnvPromoteKeep.write old after d (hd (W 0) rs) K (proj1 Space))).
    exact (IH (hd (W 0) (tl rs)) (add d (W 1)) (sub n (W 1))
      (State middle (localsInit [])) _ _ Prefix
      (AguaLEnvPromoteStores.remaining old d n Space Empty) (from_run _ _ _ _ _ _ Tail)).
Qed.

Lemma name_slice old fuel src d s values t :
  Keep old (heap s) -> Room old d 2 ->
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel)
    "rci_name_sl" [src;d] s = Ok (values,t) ->
  Keep old (heap t).
Proof.
  intros Kept Space Call.
  destruct (@invoke_body _ _ _ _ _ _ _ _ slice_code Call) as (sig & last & Body & _ & Final).
  destruct fuel as [|k]; [discriminate|]. rewrite exec_unroll in Body.
  cbn [AguaCheckerSourceFn1382 body] in Body. reduce_body Body.
  rewrite invoke_from_run in Body. cbn [heap] in Body.
  destruct (run AguaCheckerSourceProgram k "rom_u64" [src] (heap s))
    as [[counts m1]|err] eqn:Read; reduce_body Body; [|discriminate].
  pose proof (stable_run old "rom_u64" _ _ _ _ _ eq_refl Kept Read) as A.
  rewrite invoke_from_run in Body. cbn [heap setLoc] in Body.
  destruct (run AguaCheckerSourceProgram k "erec_alloc" [hd (W 0) counts] m1)
    as [[bases m2]|err] eqn:Alloc; reduce_body Body; [|discriminate].
  destruct (fresh old _ _ _ _ _ A Alloc) as [B [Reserved _]].
  destruct (bound d (words m2 (tier0 136))); reduce_body Body; [|discriminate].
  set (m3 := set64 m2 (tier0 136) d (hd (W 0) bases)) in *.
  assert (C : Keep old m3) by
    (exact (AguaLEnvPromoteKeep.write old m2 d (hd (W 0) bases) B (proj1 Space))).
  destruct (bound (add d (W 1)) (words m3 (tier0 136))); reduce_body Body; [|discriminate].
  rewrite invoke_from_run in Body. cbn [heap setHeap setLoc] in Body.
  set (m4 := set64 m3 (tier0 136) (add d (W 1)) (hd (W 0) counts)) in *.
  assert (D : Keep old m4) by
    (exact (AguaLEnvPromoteStores.write_after old m3 d 2 1 (hd (W 0) counts) C Space
      ltac:(lia) ltac:(lia))).
  destruct (run AguaCheckerSourceProgram k "rci_names_to"
    [add src (W 8);hd (W 0) bases;hd (W 0) counts] m4)
    as [[vs done]|err] eqn:Copy; reduce_body Body; [|discriminate].
  injection Body as Signal StateEq. subst sig last t.
  exact (names old k (add src (W 8)) _ _ (State m4 (localsInit [])) _ _
    D Reserved (from_run _ _ _ _ _ _ Copy)).
Qed.

Lemma header old fuel src d s values t :
  Keep old (heap s) -> Room old d 4 ->
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel)
    "rci_cv" [src;d] s = Ok (values,t) ->
  Keep old (heap t).
Proof.
  intros Kept Space Call.
  destruct (@invoke_body _ _ _ _ _ _ _ _ header_code Call) as (sig & last & Body & _ & Final).
  destruct fuel as [|k]; [discriminate|]. rewrite exec_unroll in Body.
  cbn [AguaCheckerSourceFn1379 body] in Body. reduce_body Body.
  rewrite invoke_from_run in Body. cbn [heap] in Body.
  destruct (run AguaCheckerSourceProgram k "rom_name" [src] (heap s))
    as [[ns m1]|err] eqn:Name; reduce_body Body; [|discriminate].
  pose proof (stable_run old "rom_name" _ _ _ _ _ eq_refl Kept Name) as A.
  destruct (bound d (words m1 (tier0 136))); reduce_body Body; [|discriminate].
  rewrite invoke_from_run in Body. cbn [heap setHeap setLoc] in Body.
  set (m2 := set64 m1 (tier0 136) d (hd (W 0) ns)) in *.
  assert (B : Keep old m2) by
    (exact (AguaLEnvPromoteKeep.write old m1 d (hd (W 0) ns) A (proj1 Space))).
  destruct (run AguaCheckerSourceProgram k "rci_name_sl" [hd (W 0) (tl ns);add d (W 1)] m2)
    as [[next m3]|err] eqn:Slice; reduce_body Body; [|discriminate].
  assert (Pair : Room old (add d (W 1)) 2)
    by (apply (AguaLEnvPromoteKeep.offset old d 4 1 2 Space); lia).
  pose proof (name_slice old k _ (add d (W 1)) (State m2 (localsInit [])) _ _
    B Pair (from_run _ _ _ _ _ _ Slice)) as C.
  rewrite invoke_from_run in Body. cbn [heap setLoc] in Body.
  destruct (run AguaCheckerSourceProgram k "rom_expr" [hd (W 0) next] m3)
    as [[expr m4]|err] eqn:Expr; reduce_body Body; [|discriminate].
  pose proof (stable_run old "rom_expr" _ _ m3 _ _ eq_refl C Expr) as D.
  destruct (bound (add d (W 3)) (words m4 (tier0 136))); reduce_body Body; [|discriminate].
  injection Body as Signal StateEq. subst sig last t.
  exact (AguaLEnvPromoteStores.write_after old m4 d 4 3 (hd (W 0) expr)
    D Space ltac:(lia) ltac:(lia)).
Qed.

Theorem rom_cv old fuel index s values t :
  Keep old (heap s) ->
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel)
    "rom_cv" [index] s = Ok (values,t) ->
  Keep old (heap t).
Proof.
  intros Kept Call.
  destruct (@invoke_body _ _ _ _ _ _ _ _ cv_code Call) as (sig & last & Body & _ & Final).
  destruct fuel as [|k]; [discriminate|]. rewrite exec_unroll in Body.
  cbn [AguaCheckerSourceFn1442 body] in Body. reduce_body Body.
  destruct (U (W 10) <=? U index); reduce_body Body; [discriminate|].
  rewrite invoke_from_run in Body. cbn [heap] in Body.
  destruct (run AguaCheckerSourceProgram k "rci_slot" [add (W 18) index] (heap s))
    as [[slot m1]|err] eqn:Slot; reduce_body Body; [|discriminate].
  pose proof (stable_run old "rci_slot" _ _ _ _ _ eq_refl Kept Slot) as A.
  rewrite invoke_from_run in Body. cbn [heap setLoc] in Body.
  destruct (run AguaCheckerSourceProgram k "erec_alloc" [W 4] m1)
    as [[bases m2]|err] eqn:Alloc; reduce_body Body; [|discriminate].
  destruct (fresh old _ _ _ _ _ A Alloc) as [B [Space _]].
  rewrite (U_W 4), Z.mod_small in Space by (unfold wordModulus; lia).
  rewrite invoke_from_run in Body. cbn [heap setLoc] in Body.
  destruct (run AguaCheckerSourceProgram k "rci_fresh" [] m2)
    as [[reset m3]|err] eqn:Reset; reduce_body Body; [|discriminate].
  pose proof (stable_run old "rci_fresh" _ _ _ _ _ eq_refl B Reset) as C.
  rewrite invoke_from_run in Body. cbn [heap setLoc] in Body.
  destruct (run AguaCheckerSourceProgram k "rci_cv" [hd (W 0) slot;hd (W 0) bases] m3)
    as [[vs done]|err] eqn:Header; reduce_body Body; [|discriminate].
  injection Body as Signal StateEq. subst sig last t.
  exact (header old k _ _ (State m3 (localsInit [])) _ _ C Space (from_run _ _ _ _ _ _ Header)).
Qed.

Theorem extension fuel index s values t :
  PoolSmall (heap s) ->
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel)
    "rom_cv" [index] s = Ok (values,t) ->
  ArrExt (erecP (heap s)) (erecP (heap t)).
Proof.
  intros Small Call.
  assert (Start : Keep (erecP (heap s)) (heap s)).
  { split; [exact Small|]. intros j w At. exact At. }
  exact (proj2 (rom_cv _ _ _ _ _ _ Start Call)).
Qed.
End AguaLPendingRomCv.
Print Assumptions AguaLPendingRomCv.header.
Print Assumptions AguaLPendingRomCv.extension.
