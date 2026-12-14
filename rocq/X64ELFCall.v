(** Separate the complete load interval from the ABI footprints once.
    Construct the physical entry state by mapping the file and updating
    all dynamic slots. The ABI facts and code bytes follow separately. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64SetupStoreBytes X64AbiOverlay
  X64TextImage X64ELFMapping AguaLPhysicalLayout AguaLAbiCall.
Import X64Words X64 X64SetupStoreBytes X64AbiOverlay X64TextImage
  X64ELFMapping AguaLPhysicalLayout AguaLAbiCall.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64ELFCall.

Definition separated bias base size ip ni pp np sp :=
  forall x, AbiAddress base size ip ni pp np sp x ->
    U (address x) < bias \/ 2642696 + bias <= U (address x).
Definition mapped f bias value d :=
  setMem d (install f bias value (dmem d)).

Theorem installed_call f text bias value base size ip pp sp input pins target d :
  CheckerFile f text ->
  Z.of_nat (List.length text) = 1132694 ->
  0 <= bias -> 2642696 + bias < wordModulus ->
  separated bias base size ip (List.length input) pp (List.length pins) sp ->
  AbiCall base size ip pp sp input pins target d ->
  let original := mapped f bias value d in
  BytesAt (dmem original) (W (1500476 + bias)) text /\
  TextApart (1500476 + bias) (List.length text)
    base size ip (List.length input) pp (List.length pins) sp /\
  AbiCall base size ip pp sp input pins target original.
Proof.
  intros FileOK Size Lo Hi Separate Call. split.
  - exact (installed_text f text bias value (dmem d) FileOK Size Lo Hi).
  - split.
    + intros x At. specialize (Separate x At). rewrite Size. lia.
    + refine (abi_call_agree _ _ _ _ _ _ _ _ d (mapped f bias value d) Call eq_refl _).
      intros x At.
      exact (installed_outside f text bias value (dmem d) _ FileOK (Separate x At)).
Qed.

End X64ELFCall.
Print Assumptions X64ELFCall.installed_call.
