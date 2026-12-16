(** The quotient kind is the seventh physical word of the prepared row.
    A successful QType installs the full annotated quotient basis. The
    constructor, lift and induction rows only perform pin validation. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool ZArith.ZArith.
From ConLeche Require Import Syntax SourceInstallSkel X64Words X64CompilerBin
  AguaL AguaLStage AguaLArenaMemory AguaLArenaPromotionList AguaLEnvPromoteCv
  AguaLFrontUtf8Syntax AguaLFrontUtf8Declarations AguaLFrontDeclAcceptedMetadata
  AguaLFrontDeclPushGeometry AguaLFrontDeclRichAssembly AguaLFrontDeclRowMeaning
  AguaLDeclRowNames AguaLInstallSourceSelection AguaLErecCiWrites
  AguaCheckerSourceProgram AguaCheckerSourcePart006 AguaCheckerPinStage
  AguaLPendingChoice AguaLPendingPinFrame AguaLPendingInstallFrame AguaLPendingCheckDecl
  AguaLPendingMachineStep AguaLPendingSourceWidth AguaLPendingBasisCount AguaLPendingBasisWidth.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLArenaMemory
  AguaLArenaPromotionList AguaLEnvPromoteCv AguaLFrontUtf8Syntax AguaLFrontUtf8Declarations
  AguaLFrontDeclAcceptedMetadata AguaLFrontDeclPushGeometry AguaLFrontDeclRichAssembly
  AguaLFrontDeclRowMeaning AguaLDeclRowNames AguaLInstallSourceSelection AguaLErecCiWrites
  AguaLPendingChoice AguaLPendingPinFrame AguaLPendingMachineStep
  AguaLPendingSourceWidth AguaLPendingBasisCount.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingQuotWidth.

Lemma lookup_quot :
  lookup AguaCheckerSourceProgram "check_decl_quot" = Some AguaCheckerSourceFn0214.
Proof. reflexivity. Qed.

Lemma field_index index : add (W 7) (mul (W 8) index) = declField index 6.
Proof.
  unfold declField. rewrite <- decl_lookup_base.
  rewrite (X64CompilerBin.add_comm (add (W 1) (mul (W 8) index)) (W 6)), <- add_assoc.
  reflexivity.
Qed.

Local Opaque AguaCheckerSourceProgram exec invoke run W U add mul ld64 decodeExpr decodeConstant.

Lemma form cv value height fields original q decoded :
  DeclarationForm cv value height fields original ->
  decodeDeclaration original = Some (DeclQuot q decoded) ->
  QuotientWords (hd (W 0) (tl fields)) q.
Proof.
  intros Form Decode.
  destruct Form as [ |hint h Hint| | |aux kind Kind]; cbn [decodeDeclaration] in Decode;
    destruct (decodeConstant cv); try discriminate.
  - cbn [optionBind] in Decode. destruct (decodeExpr value); discriminate.
  - cbn [optionBind] in Decode. destruct (decodeExpr value); discriminate.
  - cbn [optionBind] in Decode. destruct (decodeExpr value); discriminate.
  - injection Decode as Same Other. subst q. exact Kind.
Qed.

Lemma row base i q cv :
  ContextAt base i (DeclQuot q cv) ->
  QuotientWords (declWord base (W (Z.of_nat i)) 7) q.
Proof.
  intros (names & levels & raw & (original & At & Decode & Full) & _).
  destruct Full as [[Ordinary _]|(infos & params & lower & Block & _)].
  - destruct Ordinary as (c & value & Constant & Form & Body).
    pose proof (form _ _ _ _ _ _ _ Form Decode) as Metadata.
    unfold declWord. rewrite field_index. exact Metadata.
  - rewrite Decode in Block. discriminate.
Qed.

Local Ltac reduce_body H :=
  cbn [bind step evalC evalCmp evalE evalArgs evalBin heap locals localsInit nth
       setLocs setLoc Nat.eqb hd tl] in H.

Lemma action base idx q cv v fuel s values t :
  Frame base (heap s) -> ROM (heap s) ->
  QuotientWords (declWord base idx 7) q ->
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel)
    "check_decl_quot" [idx;v] s = Ok (values,t) ->
  U (hd (W 0) values) = U v + Z.of_nat (width (DeclQuot q cv)).
Proof.
  intros Arrays Pins Metadata Run.
  destruct (@invoke_body _ _ _ _ _ _ _ _ lookup_quot Run)
    as (sig & last & Body & Result & _).
  destruct fuel as [|k]; [rewrite exec_zero in Body; discriminate|].
  rewrite exec_unroll in Body. cbn [AguaCheckerSourceFn0214 body] in Body. reduce_body Body.
  destruct (ld64 (heap s) (tier0 67) (add (W 7) (mul (W 8) idx)))
    as [aux|err] eqn:Loaded; reduce_body Body; [|discriminate].
  assert (Read : aux = declWord base idx 7).
  { exact (AguaLPendingPinFrame.field base _ _ _ Arrays Loaded). }
  rewrite Read in Body.
  destruct q; cbn [QuotientWords] in Metadata; try contradiction;
    rewrite Metadata in Body.
  - assert (T11 : X64Words.eqb (W 1) (W 1) = true)
      by (unfold X64Words.eqb; rewrite !U_W; reflexivity).
    rewrite T11 in Body. reduce_body Body.
    rewrite invoke_from_run in Body. cbn [heap setLoc] in Body.
    destruct (run AguaCheckerSourceProgram k "erec_ci" [idx;W 0] (heap s))
      as [[records m1]|err] eqn:Ci; reduce_body Body; [|discriminate].
    rewrite invoke_from_run in Body. cbn [heap setLoc] in Body.
    destruct (run AguaCheckerSourceProgram k "quot_pin_hit"
      [W 0;add (hd (W 0) records) (W 1)] m1)
      as [[answer m2]|err] eqn:Pin; reduce_body Body; [|discriminate].
    destruct (X64Words.eqb (hd (W 0) answer) (W 0)); reduce_body Body; [discriminate|].
    assert (T00 : X64Words.eqb (W 0) (W 0) = true)
      by (unfold X64Words.eqb; rewrite !U_W; reflexivity).
    rewrite T00 in Body. reduce_body Body.
    rewrite invoke_from_run in Body. cbn [heap setLoc] in Body.
    destruct (run AguaCheckerSourceProgram k "check_basis_decl" [v;W 4] m2)
      as [[replies final]|err] eqn:Install; reduce_body Body; [|discriminate].
    injection Body as Signal Final. subst sig. rewrite Result.
    pose proof (retained _ _ _ _ _ _ Pins Ci) as Before.
    pose proof (retained _ _ _ _ _ _ Before Pin) as After.
    exact (AguaLPendingBasisWidth.check k v BasisQuot (State m2 (localsInit []))
      replies _ After (from_run _ _ _ _ _ _ Install)).
  - assert (T21 : X64Words.eqb (W 2) (W 1) = false)
      by (unfold X64Words.eqb; rewrite !U_W; reflexivity).
    rewrite T21 in Body. reduce_body Body.
    assert (T22 : X64Words.eqb (W 2) (W 2) = true)
      by (unfold X64Words.eqb; rewrite !U_W; reflexivity).
    rewrite T22 in Body. reduce_body Body.
    rewrite invoke_from_run in Body. cbn [heap setLoc] in Body.
    destruct (run AguaCheckerSourceProgram k "erec_ci" [idx;W 0] (heap s))
      as [[records m1]|err] eqn:Ci; reduce_body Body; [|discriminate].
    rewrite invoke_from_run in Body. cbn [heap setLoc] in Body.
    destruct (run AguaCheckerSourceProgram k "quot_pin_hit"
      [W 1;add (hd (W 0) records) (W 1)] m1)
      as [[answer m2]|err] eqn:Pin; reduce_body Body; [|discriminate].
    destruct (X64Words.eqb (hd (W 0) answer) (W 0)); reduce_body Body; [discriminate|].
    assert (T10 : X64Words.eqb (W 1) (W 0) = false)
      by (unfold X64Words.eqb; rewrite !U_W; reflexivity).
    rewrite T10 in Body. reduce_body Body.
    injection Body as Signal Final. subst sig. rewrite Result.
    change (U v = U v + 0). symmetry. apply Z.add_0_r.
  - assert (T31 : X64Words.eqb (W 3) (W 1) = false)
      by (unfold X64Words.eqb; rewrite !U_W; reflexivity).
    rewrite T31 in Body. reduce_body Body.
    assert (T32 : X64Words.eqb (W 3) (W 2) = false)
      by (unfold X64Words.eqb; rewrite !U_W; reflexivity).
    rewrite T32 in Body. reduce_body Body.
    assert (T33 : X64Words.eqb (W 3) (W 3) = true)
      by (unfold X64Words.eqb; rewrite !U_W; reflexivity).
    rewrite T33 in Body. reduce_body Body.
    rewrite invoke_from_run in Body. cbn [heap setLoc] in Body.
    destruct (run AguaCheckerSourceProgram k "erec_ci" [idx;W 0] (heap s))
      as [[records m1]|err] eqn:Ci; reduce_body Body; [|discriminate].
    rewrite invoke_from_run in Body. cbn [heap setLoc] in Body.
    destruct (run AguaCheckerSourceProgram k "quot_pin_hit"
      [W 2;add (hd (W 0) records) (W 1)] m1)
      as [[answer m2]|err] eqn:Pin; reduce_body Body; [|discriminate].
    destruct (X64Words.eqb (hd (W 0) answer) (W 0)); reduce_body Body; [discriminate|].
    assert (T20 : X64Words.eqb (W 2) (W 0) = false)
      by (unfold X64Words.eqb; rewrite !U_W; reflexivity).
    rewrite T20 in Body. reduce_body Body.
    injection Body as Signal Final. subst sig. rewrite Result.
    change (U v = U v + 0). symmetry. apply Z.add_0_r.
  - assert (T41 : X64Words.eqb (W 4) (W 1) = false)
      by (unfold X64Words.eqb; rewrite !U_W; reflexivity).
    rewrite T41 in Body. reduce_body Body.
    assert (T42 : X64Words.eqb (W 4) (W 2) = false)
      by (unfold X64Words.eqb; rewrite !U_W; reflexivity).
    rewrite T42 in Body. reduce_body Body.
    assert (T43 : X64Words.eqb (W 4) (W 3) = false)
      by (unfold X64Words.eqb; rewrite !U_W; reflexivity).
    rewrite T43 in Body. reduce_body Body.
    rewrite invoke_from_run in Body. cbn [heap setLoc] in Body.
    destruct (run AguaCheckerSourceProgram k "erec_ci" [idx;W 0] (heap s))
      as [[records m1]|err] eqn:Ci; reduce_body Body; [|discriminate].
    rewrite invoke_from_run in Body. cbn [heap setLoc] in Body.
    destruct (run AguaCheckerSourceProgram k "quot_pin_hit"
      [W 3;add (hd (W 0) records) (W 1)] m1)
      as [[answer m2]|err] eqn:Pin; reduce_body Body; [|discriminate].
    destruct (X64Words.eqb (hd (W 0) answer) (W 0)); reduce_body Body; [discriminate|].
    assert (T30 : X64Words.eqb (W 3) (W 0) = false)
      by (unfold X64Words.eqb; rewrite !U_W; reflexivity).
    rewrite T30 in Body. reduce_body Body.
    injection Body as Signal Final. subst sig. rewrite Result.
    change (U v = U v + 0). symmetry. apply Z.add_0_r.
Qed.

Theorem exceptional base i q cv v :
  ContextAt base i (DeclQuot q cv) ->
  ROM base ->
  Exceptional base i (DeclQuot q cv) v.
Proof.
  intros Source [tail Prefix] fuel s values t [Arrays [Bytes _]] Run.
  assert (Pins : ROM (heap s)) by (exists tail; exact (eq_trans Bytes Prefix)).
  pose proof (row _ _ _ _ Source) as Metadata.
  pose proof (AguaLPendingCheckDecl.tag _ _ _ Source) as Tag.
  change (declWord base (W (Z.of_nat i)) 1 = W 5) in Tag.
  destruct (@invoke_body _ _ _ _ _ _ _ _ AguaLPendingCheckDecl.code Run)
    as (sig & last & Body & Result & _).
  destruct fuel as [|k]; [rewrite exec_zero in Body; discriminate|].
  rewrite exec_unroll in Body. cbn [AguaCheckerSourceFn0210 body] in Body.
  set (idx := W (Z.of_nat i)) in *. reduce_body Body.
  destruct (ld64 (heap s) (tier0 67) (add (W 1) (mul (W 8) idx)))
    as [actual|err] eqn:Loaded; reduce_body Body; [|discriminate].
  assert (Read : actual = declWord base idx 1).
  { exact (AguaLPendingPinFrame.field base _ _ _ Arrays Loaded). }
  rewrite Read, Tag in Body.
  assert (T56 : X64Words.eqb (W 5) (W 6) = false)
    by (unfold X64Words.eqb; rewrite !U_W; reflexivity).
  rewrite T56 in Body. reduce_body Body.
  assert (T51 : X64Words.eqb (W 5) (W 1) = false)
    by (unfold X64Words.eqb; rewrite !U_W; reflexivity).
  rewrite T51 in Body. reduce_body Body.
  assert (T52 : X64Words.eqb (W 5) (W 2) = false)
    by (unfold X64Words.eqb; rewrite !U_W; reflexivity).
  rewrite T52 in Body. reduce_body Body.
  assert (T53 : X64Words.eqb (W 5) (W 3) = false)
    by (unfold X64Words.eqb; rewrite !U_W; reflexivity).
  rewrite T53 in Body. reduce_body Body.
  assert (T54 : X64Words.eqb (W 5) (W 4) = false)
    by (unfold X64Words.eqb; rewrite !U_W; reflexivity).
  rewrite T54 in Body. reduce_body Body.
  assert (T55 : X64Words.eqb (W 5) (W 5) = true)
    by (unfold X64Words.eqb; rewrite !U_W; reflexivity).
  rewrite T55 in Body. reduce_body Body.
  rewrite invoke_from_run in Body. cbn [heap setLoc] in Body.
  destruct (run AguaCheckerSourceProgram k "check_decl_quot" [idx;v] (heap s))
    as [[replies after]|err] eqn:Call; reduce_body Body; [|discriminate].
  injection Body as Signal Final. subst sig. rewrite Result, predicted.
  exact (action base idx q cv v k (State (heap s) (localsInit [])) replies _
    Arrays Pins Metadata (from_run _ _ _ _ _ _ Call)).
Qed.

End AguaLPendingQuotWidth.
Print Assumptions AguaLPendingQuotWidth.row AguaLPendingQuotWidth.action
  AguaLPendingQuotWidth.exceptional.
