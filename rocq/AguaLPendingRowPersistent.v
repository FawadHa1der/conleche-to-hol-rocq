(** The physical readback in a prepared source row happens with CTL[1]
    clear. Thus none of the four kinds of handles in a deferred value
    group can point to scratch. This test concerns the prepared heap,
    not the later reset heap where scratch is already open. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLArenaMemory
  AguaLArenaHandle AguaLArenaHandleBitOps AguaLArenaNamePhysicalView
  AguaLArenaNameMemoryReadback AguaLArenaNameMemorySyntax AguaLArenaExprPhysical
  AguaLArenaExprMemoryReadback AguaLArenaFullExprMemory AguaLFrontNameMeaning
  AguaLFrontApplyDeclCode AguaLFrontDeclPushCode AguaLFrontDeclPushGeometry
  AguaLFrontDeclRowMeaning AguaLFrontFullDeclarationRow AguaLFrontFullDeclarationArena
  AguaLDlpCopy AguaLErecCiWrites AguaLEnvRec AguaLEnvRecCi AguaLEnvInstallValue
  AguaLInstallDeferred AguaLEnvPromoteBounds AguaLPendingPhysicalBounds.
Import ListNotations X64Words X64CompilerBin AguaL AguaLArenaMemory
  AguaLArenaHandle AguaLArenaHandleBitOps AguaLArenaNamePhysicalView
  AguaLArenaNameMemoryReadback AguaLArenaNameMemorySyntax AguaLArenaExprPhysical
  AguaLArenaExprMemoryReadback AguaLArenaFullExprMemory AguaLFrontNameMeaning
  AguaLFrontApplyDeclCode AguaLFrontDeclPushCode AguaLFrontDeclPushGeometry
  AguaLFrontDeclRowMeaning AguaLFrontFullDeclarationRow AguaLFrontFullDeclarationArena
  AguaLDlpCopy AguaLErecCiWrites AguaLEnvRec AguaLEnvRecCi AguaLEnvInstallValue
  AguaLEnvPromoteBounds.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingRowPersistent.

Local Lemma base i : add (W 1) (mul (W 8) i) = declRowBase i.
Proof. unfold declRowBase. f_equal. unfold mul. f_equal. apply Z.mul_comm. Qed.

Local Opaque U W add mul readWord decode.

Local Lemma row_address i f :
  add (W (1 + f)) (mul (W 8) i) = declField i f.
Proof.
  unfold declField. rewrite <- base, (X64CompilerBin.add_comm
    (add (W 1) (mul (W 8) i)) (W f)), <- add_assoc.
  f_equal. apply U_injective. rewrite add_unsigned, !U_W.
  rewrite <- Z.add_mod by discriminate. f_equal. lia.
Qed.

Lemma row_words m i :
  declarationRow m i =
    [declWord m i 1;declWord m i 2;declWord m i 3;declWord m i 4;
     declWord m i 5;declWord m i 6;declWord m i 7;declWord m i 8].
Proof.
  transitivity (map (fun f => declWord m i (1 + Z.of_nat f)) (seq 0 8)); [|reflexivity].
  unfold declarationRow, declWord. apply map_ext. intro f. rewrite row_address. reflexivity.
Qed.

Definition Closed := AguaLPendingPhysicalBounds.Closed.

Lemma name m h n :
  FrontNameMeaning m h n -> AguaLPendingPhysicalBounds.Name m h.
Proof.
  intros [fuel Read]. unfold denoteMemorySyntaxName in Read.
  destruct fuel as [|fuel]; [discriminate|]. cbn [denoteMemoryName] in Read.
  destruct (physicalNameView m h) as [node|] eqn:View; [exists node; exact View|discriminate].
Qed.

Lemma expression levels m h e :
  FullExpressionReadback levels m h e -> AguaLPendingPhysicalBounds.Expr m h.
Proof.
  intros (nf & lf & fuel & Read). unfold denoteFullMemoryExpr in Read.
  destruct fuel as [|fuel]; [discriminate|]. cbn [denoteMemoryExpr] in Read.
  destruct (physicalExprView m h) as [node|] eqn:View; [exists node; exact View|discriminate].
Qed.

Lemma parameters m hs ns :
  Forall2 (FrontNameMeaning m) hs ns -> Forall (AguaLPendingPhysicalBounds.Name m) hs.
Proof.
  intro Rows. induction Rows as [|h n hs ns Read Tail IH].
  - constructor.
  - constructor; [exact (name _ _ _ Read)|exact IH].
Qed.

Lemma value_tag tag ci code vk :
  AguaLInstallDeferred.Tagged tag ci code vk -> declHasValue tag = true.
Proof.
  intros [[-> _]|[[-> _]|[-> _]]]; unfold declHasValue; rewrite U_W; reflexivity.
Qed.

Theorem physical_row levels m index declaration ci code vk :
  FullDeclarationRow levels m index declaration ->
  AguaLInstallDeferred.Tagged (declWord m index 1) ci code vk ->
  AguaLPendingPhysicalBounds.Views m index.
Proof.
  intros [Ordinary | (infos & params & lower & _ & Permanent & _)] Tag.
  - destruct Ordinary as [(cv0 & val & [Name [Params TypeRead]] & _ & Body) _].
    rewrite (row_words m index) in Name, Params, TypeRead, Body.
    cbn [nth] in Name, Params, TypeRead, Body.
    specialize (Body (value_tag _ _ _ _ Tag)).
    split; [exact (name _ _ _ Name)|].
    split; [exact (parameters _ _ _ Params)|].
    split; [exact (expression _ _ _ _ TypeRead)|exact (expression _ _ _ _ Body)].
  - destruct Permanent as (base0 & count & param & Row & _).
    rewrite row_words in Row. apply (f_equal (hd (W 0))) in Row. cbn [hd] in Row.
    pose proof (value_tag _ _ _ _ Tag) as Value. rewrite Row in Value.
    unfold declHasValue in Value. rewrite U_W in Value. discriminate.
Qed.

Theorem persistent_row levels m index declaration ci code vk :
  Closed m ->
  FullDeclarationRow levels m index declaration ->
  AguaLInstallDeferred.Tagged (declWord m index 1) ci code vk ->
  Persistent (installedGroup m index vk).
Proof.
  intros Flag Live Tag.
  exact (AguaLPendingPhysicalBounds.viewed _ _ _ Flag
    (physical_row _ _ _ _ _ _ _ Live Tag)).
Qed.

Theorem persistent_at levels m declarations i ci code vk :
  Closed m ->
  FullDeclarationArena levels m declarations ->
  (i < List.length declarations)%nat ->
  AguaLInstallDeferred.Tagged (declWord m (W (Z.of_nat i)) 1) ci code vk ->
  Persistent (installedGroup m (W (Z.of_nat i)) vk).
Proof.
  intros Flag [_ Rows] Inside Tag. apply nth_error_Some in Inside.
  destruct (nth_error declarations i) as [d|] eqn:Row; [|contradiction].
  exact (persistent_row _ _ _ _ _ _ _ Flag (Rows i d Row) Tag).
Qed.

End AguaLPendingRowPersistent.
Print Assumptions AguaLPendingRowPersistent.persistent_at.
