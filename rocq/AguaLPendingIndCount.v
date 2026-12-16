(** Count and common parameter field of the exact prepared block.
    Both are tied to the returned words of the actual records copy. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool ZArith.ZArith.
From ConLeche Require Import Syntax X64Words X64CompilerBin AguaL AguaLStage
  AguaLArenaPromotionList AguaLErecCiWrites AguaLEnvPromoteCv
  AguaLFrontUtf8Syntax AguaLFrontUtf8Declarations AguaLFrontDeclRichAssembly
  AguaLFrontDeclRowMeaning AguaLPreparedSourceRows AguaLPendingChoice
  AguaLPendingPinFrame AguaLPendingInstallFrame AguaLPendingRowPersistent
  AguaLPendingIndBlock AguaLPendingCheckDecl AguaCheckerSourceProgram
  AguaCheckerSourcePart006 AguaCheckerSourcePart022.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLArenaPromotionList
  AguaLErecCiWrites AguaLEnvPromoteCv AguaLFrontUtf8Syntax AguaLFrontUtf8Declarations
  AguaLFrontDeclRichAssembly AguaLFrontDeclRowMeaning AguaLPreparedSourceRows
  AguaLPendingChoice AguaLPendingPinFrame AguaLPendingInstallFrame.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingIndCount.
Local Opaque AguaCheckerSourceProgram exec invoke run W U add mul ld64 decodeExpr decodeConstant.

Lemma ordinary cv value height fields original infos params :
  DeclarationForm cv value height fields original ->
  decodeDeclaration original = Some (DeclInd infos params) -> False.
Proof.
  intros Form Decode. destruct Form; cbn [decodeDeclaration] in Decode;
    destruct (decodeConstant cv); try discriminate;
    cbn [optionBind] in Decode; destruct (decodeExpr value); discriminate.
Qed.

Lemma counts base i infos params :
  ContextAt base i (DeclInd infos params) ->
  U (declWord base (W (Z.of_nat i)) 4) = Z.of_nat (List.length infos) /\
  U (declWord base (W (Z.of_nat i)) 5) = Z.of_nat params.
Proof.
  intros (names & levels & raw & (original & At & Decode & Full) & _).
  destruct Full as [[RowAt _]|(block & np & lower & Block & Permanent & _)].
  - destruct RowAt as (cv & value & Constant & Form & _).
    exfalso. exact (ordinary _ _ _ _ _ _ _ Form Decode).
  - rewrite Decode in Block. injection Block as Same Param. subst block np.
    destruct Permanent as (offset & count & p & Fields & Size & Params & _).
    rewrite AguaLPendingRowPersistent.row_words in Fields.
    pose proof (f_equal (fun fields => nth 3 fields (W 0)) Fields) as Count.
    pose proof (f_equal (fun fields => nth 4 fields (W 0)) Fields) as ParameterField.
    cbn [nth] in Count, ParameterField.
    rewrite Count, ParameterField. exact (conj Size Params).
Qed.

Local Ltac reduce_body H :=
  cbn [bind step evalC evalCmp evalE evalArgs evalBin heap locals localsInit nth
       setLocs setLoc Nat.eqb hd tl negb] in H.

Lemma copied base fuel idx m values after :
  Frame base m ->
  run AguaCheckerSourceProgram fuel "ind_block_to_erec" [idx] m = Ok (values,after) ->
  hd (W 0) (tl values) = declWord base idx 4.
Proof.
  intros Arrays Run.
  destruct (@invoke_body _ _ _ _ _ _ _ _ AguaLPendingIndBlock.block_code
    (from_run _ _ _ _ _ _ Run)) as (sig & last & Body & Result & _).
  destruct fuel as [|k]; [rewrite exec_zero in Body; discriminate|].
  rewrite exec_unroll in Body. cbn [AguaCheckerSourceFn0729 body] in Body. reduce_body Body.
  destruct (ld64 m (tier0 67) (add (W 3) (mul (W 8) idx))) as [off|err];
    reduce_body Body; [|discriminate].
  destruct (ld64 m (tier0 67) (add (W 4) (mul (W 8) idx))) as [n|err] eqn:Read;
    reduce_body Body; [|discriminate].
  rewrite invoke_from_run in Body. cbn [heap setLoc] in Body.
  destruct (run AguaCheckerSourceProgram k "erec_alloc" [n] m)
    as [[bases m1]|err]; reduce_body Body; [|discriminate].
  rewrite invoke_from_run in Body. cbn [heap setLoc] in Body.
  destruct (run AguaCheckerSourceProgram k "ind_copy_go" [hd (W 0) bases;off;n] m1)
    as [[reply final]|err]; reduce_body Body; [|discriminate].
  injection Body as Signal Final. subst sig. rewrite Result.
  exact (AguaLPendingPinFrame.field base _ _ _ Arrays Read).
Qed.

Theorem dispatch base i infos params v fuel s values t :
  ContextAt base i (DeclInd infos params) -> Live base (heap s) ->
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel)
    "check_decl" [W (Z.of_nat i);v] s = Ok (values,t) ->
  exists k blocks packed p answers final,
    run AguaCheckerSourceProgram k "ind_block_to_erec" [W (Z.of_nat i)] (heap s) =
      Ok (blocks,packed) /\
    Live base packed /\
    U (hd (W 0) (tl blocks)) = Z.of_nat (List.length infos) /\
    ld64 packed (tier0 67) (add (W 5) (mul (W 8) (W (Z.of_nat i)))) = Ok p /\
    U p = Z.of_nat params /\
    run AguaCheckerSourceProgram k "check_ind_decl"
      [v;hd (W 0) blocks;hd (W 0) (tl blocks);p] packed = Ok (answers,final) /\
    hd (W 0) values = hd (W 0) answers.
Proof.
  intros Source Entry Run.
  pose proof (AguaLPendingCheckDecl.tag _ _ _ Source) as Tag.
  change (declWord base (W (Z.of_nat i)) 1 = W 6) in Tag.
  destruct (counts _ _ _ _ Source) as [Size Param].
  destruct (@invoke_body _ _ _ _ _ _ _ _ AguaLPendingCheckDecl.code Run)
    as (sig & last & Body & Result & _).
  destruct fuel as [|k]; [rewrite exec_zero in Body; discriminate|].
  rewrite exec_unroll in Body. cbn [AguaCheckerSourceFn0210 body] in Body.
  set (idx := W (Z.of_nat i)) in *. reduce_body Body.
  destruct (ld64 (heap s) (tier0 67) (add (W 1) (mul (W 8) idx)))
    as [actual|err] eqn:Loaded; reduce_body Body; [|discriminate].
  assert (Read : actual = declWord base idx 1).
  { exact (AguaLPendingPinFrame.field base _ _ _ (proj1 Entry) Loaded). }
  rewrite Read, Tag, X64Words.eqb_refl in Body. reduce_body Body.
  rewrite invoke_from_run in Body. cbn [heap setLoc] in Body.
  destruct (run AguaCheckerSourceProgram k "ind_block_to_erec" [idx] (heap s))
    as [[blocks packed]|err] eqn:Copy; reduce_body Body; [|discriminate].
  destruct (ld64 packed (tier0 67) (add (W 5) (mul (W 8) idx)))
    as [p|err] eqn:ParameterRead; reduce_body Body; [|discriminate].
  rewrite invoke_from_run in Body. cbn [heap setLoc] in Body.
  destruct (run AguaCheckerSourceProgram k "check_ind_decl"
    [v;hd (W 0) blocks;hd (W 0) (tl blocks);p] packed)
    as [[answers final]|err] eqn:Check; reduce_body Body; [|discriminate].
  injection Body as Signal Final. subst sig. rewrite Result.
  assert (After : Live base packed).
  { exact (AguaLPendingInstallFrame.keep "ind_block_to_erec" k [idx]
      (State (heap s) (localsInit [])) _ _ base eq_refl eq_refl
      (from_run _ _ _ _ _ _ Copy) Entry). }
  exists k,blocks,packed,p,answers,final.
  split; [exact Copy|]. split; [exact After|]. split.
  - rewrite (copied _ _ _ _ _ _ (proj1 Entry) Copy). exact Size.
  - split; [exact ParameterRead|]. split.
    + assert (Word : p = declWord base idx 5).
      { exact (AguaLPendingPinFrame.field _ _ _ _ (proj1 After) ParameterRead). }
      rewrite Word. exact Param.
    + split; [exact Check|reflexivity].
Qed.

End AguaLPendingIndCount.
Print Assumptions AguaLPendingIndCount.counts AguaLPendingIndCount.copied
  AguaLPendingIndCount.dispatch.
