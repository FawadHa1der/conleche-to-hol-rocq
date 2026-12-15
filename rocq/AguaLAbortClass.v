(** Read the low two class bits and the remaining reason bits as
    main.c print_verdict does on an error return. Prove both fields
    are consistent with the pinned reason table. This does not yet
    identify the ConRon error that justifies a rejection or decline. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLAbortSites
  AguaLCheckerVerdictData AguaCheckerSourceProgram AguaLStatementContract.
Import X64Words X64CompilerBin AguaLAbortSites AguaLStatementContract.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLAbortClass.

Definition classBits code := evalBin BAnd code (W 3).
Definition cls e := classBits (errorCode e).
Definition reason code := Z.to_nat (U (evalBin BShr code (W 2))).
Definition consistent code :=
  let tag := classBits code in
  (X64Words.eqb tag (W 0) || X64Words.eqb tag (W 1) || X64Words.eqb tag (W 2)) &&
  match nth_error reasonTags (reason code) with
  | None => false
  | Some t => X64Words.eqb tag (W t)
  end.
Definition Listed code :=
  (classBits code = W 0 \/ classBits code = W 1 \/
   classBits code = W 2) /\
  exists t, nth_error reasonTags (reason code) = Some t /\ classBits code = W t.

Lemma listed code : consistent code = true -> Listed code.
Proof.
  unfold consistent. intros Check. apply andb_true_iff in Check as [Class Entry]. split.
  - rewrite !orb_true_iff, !X64Words.eqb_spec in Class. tauto.
  - revert Entry. destruct (nth_error reasonTags (reason code)) as [t|]; [|discriminate].
    intro Entry. exists t. split; [reflexivity|exact (proj1 (X64Words.eqb_spec _ _) Entry)].
Qed.

Definition every (_ : string) := true.
Lemma program_tags : Closed consistent every AguaCheckerSourceProgram.
Proof. apply all_bodies. vm_compute; reflexivity. Qed.

Local Opaque AguaCheckerSourceProgram AguaL.run.
Lemma checker_safe fuel f vs m :
  Allowed consistent (AguaL.run AguaCheckerSourceProgram fuel f vs m).
Proof.
  exact (run_result consistent every AguaCheckerSourceProgram fuel f vs m program_tags eq_refl).
Qed.

Lemma zero_consistent : consistent (W 0) = true.
Proof. vm_compute; reflexivity. Qed.

Lemma failure_listed A (r : AguaL.result A) e :
  Allowed consistent r -> r = AguaL.Error e -> Listed (errorCode e).
Proof.
  intros Safe Run. rewrite Run in Safe. apply listed.
  destruct e; [exact zero_consistent|exact zero_consistent|exact zero_consistent|exact Safe].
Qed.

Theorem checker_listed fuel f vs m e :
  AguaL.run AguaCheckerSourceProgram fuel f vs m = AguaL.Error e ->
  Listed (errorCode e).
Proof.
  exact (failure_listed _ _ e (checker_safe fuel f vs m)).
Qed.

End AguaLAbortClass.
Print Assumptions AguaLAbortClass.checker_listed.
