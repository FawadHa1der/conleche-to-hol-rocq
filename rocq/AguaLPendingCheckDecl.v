(** The immediate checker reloads the declaration tag. The protected
    declaration array supplies the same tag as the prepared raw row. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool ZArith.ZArith.
From ConLeche Require Import Syntax X64Words X64CompilerBin AguaL AguaLStage
  AguaLArenaMemory AguaLErecCiWrites AguaLFrontUtf8Syntax AguaLFrontUtf8Declarations
  AguaLPreparedSourceRows AguaLInstallSourceSelection AguaLInstallRowName
  AguaLPendingPinFrame AguaLPendingChoice AguaLPendingRowPersistent AguaLPendingImmediatePush
  AguaCheckerSourceProgram AguaCheckerSourcePart006.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLArenaMemory
  AguaLErecCiWrites AguaLFrontUtf8Syntax AguaLFrontUtf8Declarations
  AguaLPreparedSourceRows AguaLInstallSourceSelection AguaLInstallRowName
  AguaLPendingPinFrame AguaLPendingChoice.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingCheckDecl.

Lemma code : lookup AguaCheckerSourceProgram "check_decl" = Some AguaCheckerSourceFn0210.
Proof. reflexivity. Qed.

Local Opaque AguaCheckerSourceProgram exec invoke W U add mul ld64 decodeExpr decodeConstant.

Lemma decoded_tag original d :
  decodeDeclaration original = Some d -> declarationTag original = declarationTag d.
Proof.
  destruct original as [cv|cv body hint|cv body|cv body|kind|infos params|kind cv];
    intro Decode; cbn [decodeDeclaration] in Decode.
  - destruct (decodeConstant cv); [|discriminate].
    injection Decode as D. subst d. reflexivity.
  - destruct (decodeConstant cv); [|discriminate].
    cbn [optionBind] in Decode. destruct (decodeExpr body); [|discriminate].
    injection Decode as D. subst d. reflexivity.
  - destruct (decodeConstant cv); [|discriminate].
    cbn [optionBind] in Decode. destruct (decodeExpr body); [|discriminate].
    injection Decode as D. subst d. reflexivity.
  - destruct (decodeConstant cv); [|discriminate].
    cbn [optionBind] in Decode. destruct (decodeExpr body); [|discriminate].
    injection Decode as D. subst d. reflexivity.
  - injection Decode as D. subst d. reflexivity.
  - destruct (optionMapM decodeInfo infos); [|discriminate].
    injection Decode as D. subst d. reflexivity.
  - destruct (decodeConstant cv); [|discriminate].
    injection Decode as D. subst d. reflexivity.
Qed.

Lemma tag base i d :
  ContextAt base i d ->
  declWord base (W (Z.of_nat i)) 1 = declarationTag d.
Proof.
  intros (names & levels & raw & (original & At & Decode & Full) & _).
  destruct Full as [[Ordinary _]|(infos & params & lower & Block & Permanent & _)].
  - rewrite <- (decoded_tag _ _ Decode).
    exact (physical_tag levels base base (W (Z.of_nat i)) original eq_refl Ordinary).
  - rewrite Decode in Block. injection Block as Same. subst d.
    destruct Permanent as (offset & count & param & Fields & _).
    rewrite AguaLPendingRowPersistent.row_words in Fields.
    apply (f_equal (hd (W 0))) in Fields. exact Fields.
Qed.

Local Ltac reduce_dispatch H :=
  cbn [bind step evalC evalCmp evalE evalArgs evalBin heap locals localsInit nth
       setLocs setLoc Nat.eqb hd tl] in H.

Lemma selected base i v fuel s values t :
  Frame base (heap s) ->
  (declWord base (W (Z.of_nat i)) 1 = W 2 \/
   declWord base (W (Z.of_nat i)) 1 = W 4) ->
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel)
    "check_decl" [W (Z.of_nat i);v] s = Ok (values,t) ->
  U (hd (W 0) values) = U v + 1.
Proof.
  intros FrameAt Tags Call.
  destruct (@invoke_body _ _ _ _ _ _ _ _ code Call)
    as (signal & last & Body & Result & _).
  destruct fuel as [|k]; [rewrite exec_zero in Body; discriminate|].
  rewrite exec_unroll in Body. cbn [AguaCheckerSourceFn0210 body] in Body.
  set (idx := W (Z.of_nat i)) in *. reduce_dispatch Body.
  destruct (ld64 (heap s) (tier0 67) (add (W 1) (mul (W 8) idx)))
    as [actual|err] eqn:Loaded; reduce_dispatch Body; [|discriminate].
  assert (Read : actual = declWord base idx 1).
  { exact (AguaLPendingPinFrame.field base _ _ _ FrameAt Loaded). }
  rewrite Read in Body. destruct Tags as [Two|Four].
  - rewrite Two in Body.
    assert (Skip6 : X64Words.eqb (W 2) (W 6) = false) by (unfold X64Words.eqb; rewrite !U_W; reflexivity).
    assert (Skip1 : X64Words.eqb (W 2) (W 1) = false) by (unfold X64Words.eqb; rewrite !U_W; reflexivity).
    rewrite Skip6 in Body. reduce_dispatch Body.
    rewrite Skip1 in Body. reduce_dispatch Body.
    rewrite X64Words.eqb_refl in Body. reduce_dispatch Body.
    match type of Body with
    | context [invoke ?p ?e "check_decl_defn" ?args ?start] =>
        destruct (invoke p e "check_decl_defn" args start) as [[ret after]|err] eqn:Action;
        reduce_dispatch Body; [|discriminate];
        injection Body as Emit Done; subst signal; rewrite Result;
        exact (AguaLPendingImmediatePush.definition _ _ _ _ _ _ Action)
    end.
  - rewrite Four in Body.
    assert (Skip6 : X64Words.eqb (W 4) (W 6) = false) by (unfold X64Words.eqb; rewrite !U_W; reflexivity).
    assert (Skip1 : X64Words.eqb (W 4) (W 1) = false) by (unfold X64Words.eqb; rewrite !U_W; reflexivity).
    assert (Skip2 : X64Words.eqb (W 4) (W 2) = false) by (unfold X64Words.eqb; rewrite !U_W; reflexivity).
    assert (Skip3 : X64Words.eqb (W 4) (W 3) = false) by (unfold X64Words.eqb; rewrite !U_W; reflexivity).
    rewrite Skip6 in Body. reduce_dispatch Body.
    rewrite Skip1 in Body. reduce_dispatch Body.
    rewrite Skip2 in Body. reduce_dispatch Body.
    rewrite Skip3 in Body. reduce_dispatch Body.
    rewrite X64Words.eqb_refl in Body. reduce_dispatch Body.
    match type of Body with
    | context [invoke ?p ?e "check_decl_opaque" ?args ?start] =>
        destruct (invoke p e "check_decl_opaque" args start) as [[ret after]|err] eqn:Action;
        reduce_dispatch Body; [|discriminate];
        injection Body as Emit Done; subst signal; rewrite Result;
        exact (AguaLPendingImmediatePush.opaque_body _ _ _ _ _ _ Action)
    end.
Qed.
End AguaLPendingCheckDecl.
Print Assumptions AguaLPendingCheckDecl.tag AguaLPendingCheckDecl.selected.
