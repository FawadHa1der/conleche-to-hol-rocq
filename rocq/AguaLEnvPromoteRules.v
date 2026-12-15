(** Preservation of a live EREC prefix through the eleven-word rules of
    promote_new. The allocator's size agrees with the mathematical product
    by the guard in rec_block. Each recursive step consumes exactly one
    eleven-word destination slot. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage
  AguaLArenaPromotionList AguaLEnvPromoteCv AguaLEnvPromoteKeep
  AguaLEnvPromoteStores AguaLEnvPromoteFlow AguaCheckerSourceProgram
  AguaCheckerSourcePart042 AguaCheckerSourcePart043 AguaCheckerSourcePart046.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage
  AguaLArenaPromotionList AguaLEnvPromoteCv AguaLEnvPromoteKeep.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLEnvPromoteRules.

Lemma block_code : lookup AguaCheckerSourceProgram "rec_block" = Some AguaCheckerSourceFn1393.
Proof. reflexivity. Qed.
Lemma write_code : lookup AguaCheckerSourceProgram "rule_wr" = Some AguaCheckerSourceFn1476.
Proof. reflexivity. Qed.
Lemma rule_code : lookup AguaCheckerSourceProgram "promote_rule" = Some AguaCheckerSourceFn1354.
Proof. reflexivity. Qed.
Lemma rules_code : lookup AguaCheckerSourceProgram "promote_rules" = Some AguaCheckerSourceFn1355.
Proof. reflexivity. Qed.

Local Opaque AguaCheckerSourceProgram U W add sub mul X64Words.eqb invoke run.

Local Ltac next_body H :=
  cbn [step evalArgs evalE evalBin bind setLocs setLoc locals localsInit nth Nat.eqb hd tl heap] in H.

Lemma rec_block old fuel d a b len s values t :
  Keep old (heap s) -> Room old d 4 ->
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel)
    "rec_block" [d;a;b;len] s = Ok (values,t) ->
  Keep old (heap t) /\ Room old (hd (W 0) values) (11 * U len).
Proof.
  intros K Space Call.
  destruct (@invoke_body _ _ _ _ _ _ _ _ block_code Call)
    as (sig & u & Body & Values & Last).
  destruct fuel as [|k]; [discriminate|]. rewrite exec_unroll in Body.
  cbn [AguaCheckerSourceFn1393 body step evalC evalCmp evalE evalBin bind locals localsInit nth] in Body.
  destruct (U (W 1152921504606846976) <=? U len) eqn:Guard;
    next_body Body; [discriminate|].
  rewrite invoke_from_run in Body. cbn [heap] in Body.
  destruct (run AguaCheckerSourceProgram k "erec_alloc" [mul (W 11) len] (heap s))
    as [[bases reserved]|err] eqn:Alloc; next_body Body; [|discriminate].
  rewrite invoke_from_run in Body. cbn [heap setLoc] in Body.
  destruct (run AguaCheckerSourceProgram k "erec_wr4" [d;a;b;hd (W 0) bases;len] reserved)
    as [[writes final]|err] eqn:Write; next_body Body; [|discriminate].
  injection Body as Signal StateEq. subst sig u t values.
  apply Z.leb_gt in Guard.
  rewrite U_W, Z.mod_small in Guard by (unfold wordModulus; lia).
  assert (Size : U (mul (W 11) len) = 11 * U len).
  { rewrite mul_unsigned, U_W. change ((11 * U len) mod wordModulus = 11 * U len).
    apply Z.mod_small. pose proof (U_range len). unfold wordModulus. lia. }
  destruct (alloc old k _ (State (heap s) (localsInit [])) _ _ K
    (from_run _ _ _ _ _ _ Alloc)) as [Middle Fresh].
  split.
  - exact (AguaLEnvPromoteStores.erec_wr4 old k d _ _ _ _
      (State reserved (localsInit [])) _ _ Middle Space (from_run _ _ _ _ _ _ Write)).
  - rewrite Size in Fresh. exact Fresh.
Qed.

(** rule_wr fills the first and last triples. The five middle words are
    written separately by promote_rule. *)
Lemma rule_wr old fuel d src a b s values t :
  Keep old (heap s) -> Room old d 11 ->
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel)
    "rule_wr" [d;src;a;b] s = Ok (values,t) ->
  Keep old (heap t).
Proof.
  intros K Space Call.
  destruct (@invoke_body _ _ _ _ _ _ _ _ write_code Call)
    as (sig & u & Body & Values & Last).
  destruct fuel as [|k]; [discriminate|]. rewrite exec_unroll in Body.
  cbn [AguaCheckerSourceFn1476 body step evalArgs evalE evalBin bind locals localsInit nth] in Body.
  rewrite invoke_from_run in Body. cbn [heap] in Body.
  destruct (run AguaCheckerSourceProgram k "erec_rd2" [add src (W 1)] (heap s))
    as [[xs m1]|err] eqn:Read1; next_body Body; [|discriminate].
  rewrite invoke_from_run in Body. cbn [heap setLoc] in Body.
  destruct (run AguaCheckerSourceProgram k "erec_rd2" [add src (W 9)] m1)
    as [[ys m2]|err] eqn:Read2; next_body Body; [|discriminate].
  rewrite invoke_from_run in Body. cbn [heap setLoc] in Body.
  destruct (run AguaCheckerSourceProgram k "erec_wr3"
    [d;a;hd (W 0) xs;hd (W 0) (tl xs)] m2)
    as [[ws m3]|err] eqn:Write1; next_body Body; [|discriminate].
  rewrite invoke_from_run in Body. cbn [heap setLoc] in Body.
  destruct (run AguaCheckerSourceProgram k "erec_wr3"
    [add d (W 8);b;hd (W 0) ys;hd (W 0) (tl ys)] m3)
    as [[writes final]|err] eqn:Write2; next_body Body; [|discriminate].
  injection Body as Signal StateEq. subst sig u t values.
  pose proof (preserved old k "erec_rd2" _ (State (heap s) (localsInit [])) _ _
    eq_refl K (from_run _ _ _ _ _ _ Read1)) as K1.
  pose proof (preserved old k "erec_rd2" _ (State m1 (localsInit [])) _ _
    eq_refl K1 (from_run _ _ _ _ _ _ Read2)) as K2.
  assert (First : Room old d 3) by (unfold Room in Space |- *; lia).
  assert (Last3 : Room old (add d (W 8)) 3).
  { apply (offset old d 11 8 3 Space); lia. }
  pose proof (AguaLEnvPromoteStores.erec_wr3 old k d _ _ _
    (State m2 (localsInit [])) _ _ K2 First (from_run _ _ _ _ _ _ Write1)) as K3.
  exact (AguaLEnvPromoteStores.erec_wr3 old k (add d (W 8)) _ _ _
    (State m3 (localsInit [])) _ _ K3 Last3 (from_run _ _ _ _ _ _ Write2)).
Qed.

Lemma promote_rule old fuel f src d s values t :
  Keep old (heap s) -> Room old d 11 ->
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel)
    "promote_rule" [f;src;d] s = Ok (values,t) ->
  Keep old (heap t).
Proof.
  intros K Space Call.
  destruct (@invoke_body _ _ _ _ _ _ _ _ rule_code Call)
    as (sig & u & Body & Values & Last).
  destruct fuel as [|k]; [discriminate|]. rewrite exec_unroll in Body.
  cbn [AguaCheckerSourceFn1354 body step evalArgs evalE evalBin bind locals localsInit nth] in Body.
  rewrite invoke_from_run in Body. cbn [heap] in Body.
  destruct (run AguaCheckerSourceProgram k "pn_at" [f;src] (heap s))
    as [[n m1]|err] eqn:Pn; next_body Body; [|discriminate].
  rewrite invoke_from_run in Body. cbn [heap setLoc] in Body.
  destruct (run AguaCheckerSourceProgram k "promote_fire" [f;src] m1)
    as [[xs m2]|err] eqn:Fire; next_body Body; [|discriminate].
  rewrite invoke_from_run in Body. cbn [heap setLoc] in Body.
  destruct (run AguaCheckerSourceProgram k "pe_at" [f;add src (W 8)] m2)
    as [[e m3]|err] eqn:Pe; next_body Body; [|discriminate].
  rewrite invoke_from_run in Body. cbn [heap setLoc] in Body.
  destruct (run AguaCheckerSourceProgram k "rule_wr"
    [d;src;hd (W 0) n;hd (W 0) e] m3)
    as [[ws m4]|err] eqn:Write; next_body Body; [|discriminate].
  rewrite invoke_from_run in Body. cbn [heap setLoc] in Body.
  destruct (run AguaCheckerSourceProgram k "erec_wr5"
    [add d (W 3);hd (W 0) xs;hd (W 0) (tl xs);hd (W 0) (tl (tl xs));
     hd (W 0) (tl (tl (tl xs)));hd (W 0) (tl (tl (tl (tl xs))))] m4)
    as [[writes final]|err] eqn:Fill; next_body Body; [|discriminate].
  injection Body as Signal StateEq. subst sig u t values.
  pose proof (preserved old k "pn_at" _ (State (heap s) (localsInit [])) _ _
    eq_refl K (from_run _ _ _ _ _ _ Pn)) as K1.
  pose proof (AguaLEnvPromoteFlow.fire old k f src (State m1 (localsInit [])) _ _
    K1 (from_run _ _ _ _ _ _ Fire)) as K2.
  pose proof (preserved old k "pe_at" _ (State m2 (localsInit [])) _ _
    eq_refl K2 (from_run _ _ _ _ _ _ Pe)) as K3.
  pose proof (rule_wr old k d src _ _ (State m3 (localsInit [])) _ _
    K3 Space (from_run _ _ _ _ _ _ Write)) as K4.
  assert (Middle : Room old (add d (W 3)) 5).
  { apply (offset old d 11 3 5 Space); lia. }
  exact (AguaLEnvPromoteStores.erec_wr5 old k (add d (W 3)) _ _ _ _ _
    (State m4 (localsInit [])) _ _ K4 Middle (from_run _ _ _ _ _ _ Fill)).
Qed.

Lemma rules old fuel f src len d s values t :
  Keep old (heap s) -> Room old d (11 * U len) ->
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel)
    "promote_rules" [f;src;len;d] s = Ok (values,t) ->
  Keep old (heap t).
Proof.
  revert f src len d s values t.
  induction fuel as [|k IH]; intros f src len d s values t K Space Call;
    destruct (@invoke_body _ _ _ _ _ _ _ _ rules_code Call)
      as (sig & u & Body & Values & Last); [discriminate|].
  rewrite exec_unroll in Body.
  cbn [AguaCheckerSourceFn1355 body step evalC evalCmp evalE evalBin bind locals localsInit nth] in Body.
  destruct (X64Words.eqb len (W 0)) eqn:Empty; next_body Body.
  - injection Body as Signal StateEq. subst sig u t values. exact K.
  - rewrite invoke_from_run in Body. cbn [heap] in Body.
    destruct (run AguaCheckerSourceProgram k "promote_rule" [f;src;d] (heap s))
      as [[ws middle]|err] eqn:One; next_body Body; [|discriminate].
    rewrite invoke_from_run in Body. cbn [heap setLoc] in Body.
    destruct (run AguaCheckerSourceProgram k "promote_rules"
      [f;add src (W 11);sub len (W 1);add d (W 11)] middle)
      as [[writes final]|err] eqn:More; next_body Body; [|discriminate].
    injection Body as Signal StateEq. subst sig u t values.
    assert (Positive : 0 < U len).
    { apply X64Words.eqb_false in Empty.
      assert (Nonzero : U len <> U (W 0)) by (intro E; apply Empty; apply U_injective; exact E).
      rewrite U_W, Z.mod_small in Nonzero by (unfold wordModulus; lia).
      pose proof (U_range len). lia. }
    assert (Minus : U (sub len (W 1)) = U len - 1).
    { rewrite sub_unsigned, U_W. change ((U len - 1) mod wordModulus = U len - 1).
      apply Z.mod_small. pose proof (U_range len). lia. }
    assert (First : Room old d 11) by (unfold Room in Space |- *; lia).
    assert (Rest : Room old (add d (W 11)) (11 * U (sub len (W 1)))).
    { apply (offset old d (11 * U len) 11 _ Space); lia. }
    pose proof (promote_rule old k f src d (State (heap s) (localsInit [])) _ _
      K First (from_run _ _ _ _ _ _ One)) as K1.
    exact (IH f (add src (W 11)) (sub len (W 1)) (add d (W 11))
      (State middle (localsInit [])) _ _ K1 Rest (from_run _ _ _ _ _ _ More)).
Qed.

End AguaLEnvPromoteRules.
