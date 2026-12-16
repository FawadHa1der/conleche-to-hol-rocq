(** rci_lvls_to and rom_exprs_to use the same recursive loop. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage
  AguaLArenaPromotionList AguaLEnvPromoteCv AguaLEnvPromoteKeep AguaLEnvPromoteStores
  AguaLErecAllocMeaning AguaLErecInitializedPool AguaLEnvRec AguaLPendingDecode
  AguaLPendingDeclSafe AguaLPendingIndRec AguaLPendingRomCv AguaCheckerSourceProgram
  AguaCheckerSourcePart043 AguaCheckerSourcePart045.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLArenaPromotionList
  AguaLEnvPromoteCv AguaLEnvPromoteKeep AguaLErecAllocMeaning AguaLErecInitializedPool
  AguaLEnvRec AguaLPendingDecode AguaLPendingIndRec.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingRomVector.

Definition vector read loop :=
  FunDecl 3 5
  (Seq (Ite (Compare AguaL.Eq (Var 2) (Const (W 0))) (Return [Var 0]) Skip)
  (Seq (Call [3%nat;0%nat] read [Var 0])
  (Seq (St64 136 (Var 1) (Var 3))
  (Seq (Call [4%nat] loop [Var 0;Binary BAdd (Var 1) (Const (W 1));
    Binary BSub (Var 2) (Const (W 1))]) (Return [Var 4]))))).

Lemma levels_code : lookup AguaCheckerSourceProgram "rci_lvls_to" =
  Some (vector "rom_level" "rci_lvls_to").
Proof. change (lookup AguaCheckerSourceProgram "rci_lvls_to" = Some AguaCheckerSourceFn1381).
  reflexivity. Qed.
Lemma expr_code : lookup AguaCheckerSourceProgram "rom_exprs_to" =
  Some (vector "rom_expr" "rom_exprs_to").
Proof. change (lookup AguaCheckerSourceProgram "rom_exprs_to" = Some AguaCheckerSourceFn1449).
  reflexivity. Qed.

Local Opaque AguaCheckerSourceProgram W U add sub X64Words.eqb bound invoke run.

Local Ltac reduce_body H :=
  cbn [step evalC evalCmp evalE evalArgs evalBin bind setLocs setLoc setHeap
    locals localsInit nth Nat.eqb hd tl heap] in H.

Theorem vector_kept read loop old fuel src d n s values t :
  lookup AguaCheckerSourceProgram loop = Some (vector read loop) ->
  AguaLPendingDeclSafe.stable read = true ->
  Keep old (heap s) -> Room old d (U n) ->
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel)
    loop [src;d;n] s = Ok (values,t) ->
  Keep old (heap t).
Proof.
  intros Lookup Stable. revert src d n s values t.
  induction fuel as [|k IH]; intros src d n s values t Kept Space Run;
    destruct (@invoke_body _ _ _ _ _ _ _ _ Lookup Run)
      as (sig & last & Body & _ & Final); [discriminate|].
  subst t. cbn [heap]. rewrite exec_unroll in Body.
  cbn [vector body] in Body. reduce_body Body.
  destruct (X64Words.eqb n (W 0)) eqn:Empty; reduce_body Body.
  - injection Body as Signal StateEq. subst sig last. exact Kept.
  - rewrite invoke_from_run in Body. cbn [heap] in Body.
    destruct (run AguaCheckerSourceProgram k read [src] (heap s))
      as [[rs after]|err] eqn:Read; reduce_body Body; [|discriminate].
    pose proof (AguaLPendingRomCv.stable_run old read _ _ _ _ _ Stable Kept Read) as K.
    destruct (bound d (words after (tier0 136))); reduce_body Body; [|discriminate].
    rewrite invoke_from_run in Body. cbn [heap setHeap setLoc] in Body.
    set (middle := set64 after (tier0 136) d (hd (W 0) rs)) in *.
    destruct (run AguaCheckerSourceProgram k loop
      [hd (W 0) (tl rs);add d (W 1);sub n (W 1)] middle)
      as [[out next]|err] eqn:Tail; reduce_body Body; [|discriminate].
    injection Body as Signal StateEq. subst sig last.
    assert (Prefix : Keep old middle) by
      (exact (AguaLEnvPromoteKeep.write old after d (hd (W 0) rs) K (proj1 Space))).
    exact (IH (hd (W 0) (tl rs)) (add d (W 1)) (sub n (W 1))
      (State middle (localsInit [])) _ _ Prefix
      (AguaLEnvPromoteStores.remaining old d n Space Empty) (from_run _ _ _ _ _ _ Tail)).
Qed.


Lemma levels old k src d n m values t :
  Keep old m -> Room old d (U n) ->
  run AguaCheckerSourceProgram k "rci_lvls_to" [src;d;n] m = Ok (values,t) ->
  Keep old t.
Proof.
  intros Kept Space Run.
  exact (vector_kept "rom_level" "rci_lvls_to" old k src d n (State m (localsInit []))
    _ _ levels_code eq_refl Kept Space (from_run _ _ _ _ _ _ Run)).
Qed.
Lemma expressions old k src d n m values t :
  Keep old m -> Room old d (U n) ->
  run AguaCheckerSourceProgram k "rom_exprs_to" [src;d;n] m = Ok (values,t) ->
  Keep old t.
Proof.
  intros Kept Space Run.
  exact (vector_kept "rom_expr" "rom_exprs_to" old k src d n (State m (localsInit []))
    _ _ expr_code eq_refl Kept Space (from_run _ _ _ _ _ _ Run)).
Qed.
End AguaLPendingRomVector.
Print Assumptions AguaLPendingRomVector.levels.
Print Assumptions AguaLPendingRomVector.expressions.
