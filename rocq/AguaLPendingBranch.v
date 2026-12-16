(** Recover the pending flag from an actual install branch. The physical
    name belongs to the raw row. Decoding UTF-8 in a type or body leaves
    its name and the eligibility decision unchanged. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool ZArith.ZArith.
From ConLeche Require Import Syntax CoreNative SourceTrustStage X64Words AguaL
  AguaLArenaMemory AguaLArenaNameGraph AguaLArenaNameStores AguaLFrontNameMeaning
  AguaLFrontUtf8Syntax AguaLFrontUtf8Declarations AguaLFrontDeclRichAssembly
  AguaLFrontDeclRowMeaning AguaLFrontFullDeclarationRow AguaLPreparedSourceRows
  AguaLRomNamesPins AguaLErecCiWrites AguaLInstallRowName AguaLInstallBranchTrace
  AguaCheckerReservedNameValues AguaCheckerPinInMeaning AguaCheckerSourceProgram
  AguaLPendingRowPersistent AguaLPendingSourceOrder.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaNameGraph
  AguaLArenaNameStores AguaLFrontNameMeaning AguaLFrontUtf8Syntax
  AguaLFrontUtf8Declarations AguaLFrontDeclRichAssembly AguaLFrontDeclRowMeaning
  AguaLFrontFullDeclarationRow AguaLPreparedSourceRows AguaLRomNamesPins
  AguaLErecCiWrites AguaLInstallRowName AguaLInstallBranchTrace.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingBranch.

Local Opaque AguaCheckerSourceProgram exec invoke U W decodeExpr decodeConstant Name_mem.

Lemma decoded_eligible original d :
  decodeDeclaration original = Some d ->
  AguaLPendingSourceOrder.eligible original = AguaLPendingSourceOrder.eligible d.
Proof.
  destruct original as [cv|cv body hint|cv body|cv body|kind|infos params|kind cv];
    intro Decode; cbn [decodeDeclaration] in Decode.
  - destruct (decodeConstant cv); [|discriminate].
    injection Decode as D. subst d. reflexivity.
  - destruct (decodeConstant cv) as [h|] eqn:H; [|discriminate].
    cbn [optionBind] in Decode. destruct (decodeExpr body); [|discriminate].
    injection Decode as D. subst d. cbn [AguaLPendingSourceOrder.eligible].
    rewrite (proj1 (decode_constant_metadata _ _ H)). reflexivity.
  - destruct (decodeConstant cv); [|discriminate].
    cbn [optionBind] in Decode. destruct (decodeExpr body); [|discriminate].
    injection Decode as D. subst d. reflexivity.
  - destruct (decodeConstant cv) as [h|] eqn:H; [|discriminate].
    cbn [optionBind] in Decode. destruct (decodeExpr body); [|discriminate].
    injection Decode as D. subst d. cbn [AguaLPendingSourceOrder.eligible].
    rewrite (proj1 (decode_constant_metadata _ _ H)). reflexivity.
  - injection Decode as D. subst d. reflexivity.
  - destruct (optionMapM decodeInfo infos); [|discriminate].
    injection Decode as D. subst d. reflexivity.
  - destruct (decodeConstant cv); [|discriminate].
    injection Decode as D. subst d. reflexivity.
Qed.

Definition by_tag tag name :=
  if X64Words.eqb tag (W 2) then
    if Name_mem name CoreNative.CoreNative.natOpNames ||
       Name_mem name CoreNative.CoreNative.natDivModNames then false else true
  else if X64Words.eqb tag (W 3) then true
  else if X64Words.eqb tag (W 4) then
    if Name_mem name SourceTrustStage.SourceTrustStage.reduceOpNames then false else true
  else false.

Lemma form_flag cv body height fields original :
  DeclarationForm cv body height fields original ->
  by_tag (hd (W 0) fields) (cv_name cv) = AguaLPendingSourceOrder.eligible original.
Proof.
  intro Form. destruct Form; cbn [hd AguaLPendingSourceOrder.eligible];
    unfold by_tag, X64Words.eqb; rewrite !U_W; reflexivity.
Qed.

Lemma pin_test (b : bool) :
  X64Words.eqb (if b then W 1 else W 0) (W 0) = (if b then false else true).
Proof. destruct b; unfold X64Words.eqb; rewrite !U_W; reflexivity. Qed.

Lemma inductive_flag k entry start ci vk defer :
  locals entry 2%nat = W 6 ->
  Branch AguaCheckerSourceProgram k "pin_in" entry start ci vk defer ->
  defer = false.
Proof.
  intros Tag Trace.
  destruct Trace as [values called Two Run|Two Three|values called Two Three Four Run|Two Three Four].
  - rewrite Tag in Two. unfold X64Words.eqb in Two. rewrite !U_W in Two. discriminate.
  - rewrite Tag in Three. unfold X64Words.eqb in Three. rewrite !U_W in Three. discriminate.
  - rewrite Tag in Four. unfold X64Words.eqb in Four. rewrite !U_W in Four. discriminate.
  - reflexivity.
Qed.

Local Opaque X64Words.eqb.

Lemma ordinary_flag graph base name k entry start ci vk defer :
  NameStores graph base -> nameScratchOpen graph = false ->
  FrontNameMeaning base (locals entry 3%nat) name ->
  NamesPinned base (W 1) checkerReservedPrimaryNames ->
  words (heap entry) (tier0 128) = words base (tier0 128) ->
  Branch AguaCheckerSourceProgram k "pin_in" entry start ci vk defer ->
  defer = by_tag (locals entry 2%nat) name.
Proof.
  intros Stores Closed Name Pins Frame Trace.
  assert (Reads : forall pos, readWord (heap entry) (tier0 128) pos =
                              readWord base (tier0 128) pos).
  { intro pos. unfold readWord. rewrite Frame. reflexivity. }
  unfold by_tag.
  destruct Trace as [values called Two Run|Two Three|values called Two Three Four Run|Two Three Four].
  - rewrite Two.
    destruct (checker_pin_in_nat base graph k entry (locals entry 3%nat) name values called
      Stores Closed Name Pins Reads Run) as [_ Result].
    rewrite Result. cbn [hd]. apply pin_test.
  - rewrite Two, Three. reflexivity.
  - rewrite Two, Three, Four.
    destruct (checker_pin_in_reduce base graph k entry (locals entry 3%nat) name values called
      Stores Closed Name Pins Reads Run) as [_ Result].
    rewrite Result. cbn [hd]. apply pin_test.
  - rewrite Two, Three, Four. reflexivity.
Qed.

Theorem eligible_flag graph levels base raw i d k entry start ci vk defer :
  AguaLPreparedSourceRows.Row levels base raw i d ->
  NameStores graph base -> nameScratchOpen graph = false ->
  NamesPinned base (W 1) checkerReservedPrimaryNames ->
  words (heap entry) (tier0 128) = words base (tier0 128) ->
  locals entry 2%nat = declWord base (W (Z.of_nat i)) 1 ->
  locals entry 3%nat = installName base (W (Z.of_nat i)) ->
  AguaLInstallBranchTrace.Branch AguaCheckerSourceProgram k "pin_in" entry start ci vk defer ->
  defer = AguaLPendingSourceOrder.eligible d.
Proof.
  intros (original & At & Decode & Full) Stores Closed Pins Frame Tag Key Trace.
  set (index := W (Z.of_nat i)) in *.
  destruct Full as [[Ordinary _]|(infos & params & lower & Block & Permanent & _)].
  - destruct (AguaLInstallRowName.ordinary graph levels base base index original
      Stores eq_refl Ordinary) as (cv & body & _ & Name & Form).
    rewrite <- Key in Name.
    rewrite (ordinary_flag graph base (cv_name cv) k entry start ci vk defer
      Stores Closed Name Pins Frame Trace), Tag, <- (decoded_eligible _ _ Decode).
    exact (form_flag _ _ _ _ _ Form).
  - rewrite Decode in Block. injection Block as D. subst d.
    destruct Permanent as (offset & count & param & Fields & _).
    rewrite AguaLPendingRowPersistent.row_words in Fields.
    apply (f_equal (hd (W 0))) in Fields. cbn [hd] in Fields.
    exact (inductive_flag k entry start ci vk defer (eq_trans Tag Fields) Trace).
Qed.

End AguaLPendingBranch.
Print Assumptions
  AguaLPendingBranch.decoded_eligible
  AguaLPendingBranch.ordinary_flag
  AguaLPendingBranch.inductive_flag
  AguaLPendingBranch.eligible_flag.
