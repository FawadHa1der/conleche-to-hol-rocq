(** Both tiers receive the actual caller slice. The guarded prefix
    transports it through lit_hash, low probe and high probe. A return
    from any matching branch is terminal in the statement semantics. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat Arith.Wf_nat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaPool
  AguaLArenaPoolPrefix AguaLPendingGraphState AguaLPendingPinLiteral AguaLPendingLqPath AguaLPendingPinEffects
  AguaLPendingPinSlices AguaLPendingPinScope AguaLPendingPinProtect
  AguaCheckerSourceProgram AguaCheckerSourcePart025.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaPool
  AguaLArenaPoolPrefix AguaLPendingGraphState AguaLPendingPinLiteral AguaLPendingLqPath AguaLPendingPinEffects
  AguaLPendingPinSlices AguaLPendingPinScope AguaLPendingPinProtect.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingPinConsumers.
Local Notation P := AguaCheckerSourceProgram.

Local Opaque AguaCheckerSourceProgram invoke exec W U add.

Definition pass a b k c s := Carries a b s -> Scope k c s.
Lemma next a b k c d s :
  plain c = true -> guarded a b c = true ->
  (forall t, pass a b k d t) -> pass a b k (Seq c d) s.
Proof.
  intros Plain Safe Tail Live. split; [exact (usual _ _ _ Plain)|].
  intros t Run. exact (Tail _ (transfer _ _ _ _ _ _ Safe Run Live)).
Qed.
Lemma choose a b k test c d e s :
  guarded a b (Ite test c d) = true ->
  pass a b k c s -> pass a b k d s ->
  (forall t, pass a b k e t) -> pass a b k (Seq (Ite test c d) e) s.
Proof.
  intros Guard Left Right Tail Live. split; [exact (conj (Left Live) (Right Live))|].
  intros t Run. exact (Tail _ (transfer _ _ _ _ _ _ Guard Run Live)).
Qed.
Lemma emit a b k s outputs f args values :
  (forall vs, evalArgs args s = Ok vs -> Carries a b s -> Ready f (heap s) vs) ->
  pass a b k (Seq (Call outputs f args) (Return values)) s.
Proof.
  intros Send Live. split; [intros vs Args; exact (Send _ Args Live)|intros; exact I].
Qed.

Lemma show_pass a b k c s : pass a b k c s -> Carries a b s -> Scope k c s.
Proof. exact (fun H => H). Qed.

Local Ltac deliver :=
  apply emit; intros vs Args LiveNow; cbn [evalArgs evalE bind] in Args;
  injection Args as Eq; subst vs; split; [reflexivity|exact LiveNow].
Local Ltac forward :=
  apply next; [reflexivity|reflexivity|intro].

Lemma intern_lit k m xs :
  Ready "intern_lit" m xs ->
  Scope k (body AguaCheckerSourceFn0819) (State m (localsInit xs)).
Proof.
  intros [_ Live].
  assert (Slice : Carries 0 1 (State m (localsInit xs))).
  { exact Live. }
  refine (show_pass 0 1 k _ (State m (localsInit xs)) _ Slice).
  cbn [body AguaCheckerSourceFn0819].
  forward. forward. forward.
  apply choose; [reflexivity| |intros _; exact I|].
  - forward. forward. deliver.
  - intro. deliver.
Qed.

Lemma intern_ls k m xs :
  Ready "intern_ls" m xs ->
  Scope k (body AguaCheckerSourceFn0821) (State m (localsInit xs)).
Proof.
  intros [_ Live].
  assert (Slice : Carries 0 1 (State m (localsInit xs))).
  { exact Live. }
  refine (show_pass 0 1 k _ (State m (localsInit xs)) _ Slice).
  cbn [body AguaCheckerSourceFn0821].
  forward. forward. forward.
  apply choose; [reflexivity| |intros _; exact I|].
  - forward. forward. deliver.
  - intro. deliver.
Qed.

Lemma intern_nstr k m xs :
  Ready "intern_nstr" m xs ->
  Scope k (body AguaCheckerSourceFn0826) (State m (localsInit xs)).
Proof.
  intros [_ Live].
  assert (Slice : Carries 1 2 (State m (localsInit xs))).
  { destruct xs as [|x xs]; exact Live. }
  refine (show_pass 1 2 k _ (State m (localsInit xs)) _ Slice).
  cbn [body AguaCheckerSourceFn0826].
  forward. forward. forward.
  apply choose; [reflexivity| |intros _; exact I|].
  - forward. forward. deliver.
  - intro. deliver.
Qed.

End AguaLPendingPinConsumers.
Print Assumptions AguaLPendingPinConsumers.intern_lit
  AguaLPendingPinConsumers.intern_ls
  AguaLPendingPinConsumers.intern_nstr.
