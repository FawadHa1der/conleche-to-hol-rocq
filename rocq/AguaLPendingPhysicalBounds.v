(** A prepared physical view must be in tier zero when the scratch
    flag is clear. The row may later be installed with scratch open.
    The test and the words refer solely to the earlier prepared heap. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLArenaMemory
  AguaLArenaHandle AguaLArenaHandleBitOps AguaLArenaNamePhysicalView
  AguaLArenaExprPhysical AguaLDlpCopy AguaLErecCiWrites AguaLEnvRec AguaLEnvRecCi
  AguaLEnvInstallValue AguaLEnvPromoteVg AguaLEnvPromoteBounds
  AguaLPendingDecode AguaLPendingSuffix AguaLPendingPromotionBounds.
Import ListNotations X64Words X64CompilerBin AguaL AguaLArenaMemory
  AguaLArenaHandle AguaLArenaHandleBitOps AguaLArenaNamePhysicalView
  AguaLArenaExprPhysical AguaLDlpCopy AguaLErecCiWrites AguaLEnvRec AguaLEnvRecCi
  AguaLEnvInstallValue AguaLEnvPromoteVg AguaLEnvPromoteBounds
  AguaLPendingDecode AguaLPendingSuffix AguaLPendingPromotionBounds.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingPhysicalBounds.

Local Opaque U W readWord decode.

Lemma mask w : U w < hmodulus -> mask32 w = w.
Proof.
  intro Fit. change (evalBin BAnd w (W (Z.ones 32)) = w).
  rewrite word_and_ones by (unfold wordModulus; cbn; lia).
  rewrite Z.mod_small; [apply W_U|]. change (2^32) with hmodulus. pose proof (U_range w). lia.
Qed.

Definition Closed m := readWord m (tier0 1) (W 1) = W 0.
Definition Name m h := exists n, physicalNameView m h = Some n.
Definition Expr m h := exists e, physicalExprView m h = Some e.

Lemma name m h :
  Closed m -> Name m h -> persistent (@decode NameKind (mask32 h)) = true.
Proof.
  intros Flag [n Read]. unfold Closed in Flag. unfold physicalNameView in Read.
  destruct (U h <? hmodulus) eqn:Fit; [|discriminate].
  apply Z.ltb_lt in Fit. rewrite (mask h Fit). unfold persistent.
  cbv zeta in Read. rewrite Flag, X64Words.eqb_refl in Read.
  destruct (tier (@decode NameKind h) =? 0) eqn:Tier; [reflexivity|].
  destruct (isWide (@decode NameKind h)); discriminate.
Qed.

Lemma expression m h :
  Closed m -> Expr m h -> persistent (@decode ExprKind (mask32 h)) = true.
Proof.
  intros Flag [e Read]. unfold Closed in Flag. unfold physicalExprView in Read.
  destruct (U h <? hmodulus) eqn:Fit; [|discriminate].
  apply Z.ltb_lt in Fit. rewrite (mask h Fit). unfold persistent.
  cbv zeta in Read. rewrite Flag, X64Words.eqb_refl in Read.
  destruct (tier (@decode ExprKind h) =? 0) eqn:Tier; [reflexivity|discriminate].
Qed.

Lemma parameters m hs :
  Closed m -> Forall (Name m) hs ->
  Forall (fun h => persistent h = true) (map (@decode NameKind) (map mask32 hs)).
Proof.
  intros Flag Rows. induction Rows as [|h hs Read Tail IH].
  - constructor.
  - constructor; [exact (name _ _ Flag Read)|exact IH].
Qed.

Definition Views prepared i :=
  Name prepared (declWord prepared i 2) /\
  Forall (Name prepared) (levelArgs prepared i) /\
  Expr prepared (declWord prepared i 5) /\
  Expr prepared (declWord prepared i 6).

Theorem viewed prepared i vk :
  Closed prepared -> Views prepared i -> Persistent (installedGroup prepared i vk).
Proof.
  intros Flag (N & L & T & E).
  split; [exact (name _ _ Flag N)|]. split; [exact (parameters _ _ Flag L)|].
  split; [exact (expression _ _ Flag T)|exact (expression _ _ Flag E)].
Qed.

Theorem promoted prepared i v mid g vk c x ws :
  Closed prepared -> Views prepared (W (Z.of_nat i)) ->
  Raised prepared i v mid g vk c x ws ->
  Fits c x ws /\ installed prepared i vk c x ws = installedGroup prepared (W (Z.of_nat i)) vk /\
  decVG (erecP mid) (Z.to_nat (U g)) = Some (installedGroup prepared (W (Z.of_nat i)) vk).
Proof.
  intros Flag Live Issued.
  exact (raised_direct _ _ _ _ _ _ _ _ _ Issued (viewed _ _ _ Flag Live)).
Qed.

End AguaLPendingPhysicalBounds.
Print Assumptions AguaLPendingPhysicalBounds.promoted.
