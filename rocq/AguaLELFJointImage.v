(** Optional checker-linked specialization. The setup witness and
    serial request theorem use the same file, still with separate
    starting states. No transfer between those states is claimed. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64ELFMapping X64CallerBytes X64CallerExecution
  X64MainGrowWitness X64MainJointWitness X64MainJointRequest
  AguaLCheckerImage AguaLELFWholeImage AguaLSourceOutput
  AguaLELFPrintRequest AguaLELFRequestImage.
Import ListNotations X64Words X64 X64ELFMapping X64CallerBytes X64CallerExecution
  X64MainGrowWitness X64MainJointWitness X64MainJointRequest
  AguaLCheckerImage AguaLELFWholeImage AguaLSourceOutput
  AguaLELFPrintRequest AguaLELFRequestImage.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLELFJointImage.

Definition jointFile other := requestFile other checkerText.
Local Opaque checkerText.

Theorem joint_image other :
  Image (jointFile other) /\ FileAt (jointFile other) 1494802 phaseAText /\
  FileRanges (jointFile other).
Proof.
  destruct (combined_image other checkerText checker_extent) as
    [(Binary & (Call & Tail & Guard & Select & Serial & Output & Phase) &
        [PLT Symbols] & DataOK) Ranges].
  split; [|exact (conj Phase Ranges)]. split.
  - constructor; [exact Binary|exact Call|exact Tail|exact Guard].
  - exact (conj Select (conj Serial (conj Output (conj PLT (conj Symbols DataOK))))).
Qed.

Theorem joint_exact f p :
  Image f -> FileAt f 1494802 phaseAText -> FileRanges f ->
  octet (jointFile (octet f)) p = octet f p.
Proof.
  intros ([Binary Call Tail Guard] & Select & Serial & Output & PLT & Symbols & DataOK)
    Phase Ranges.
  apply (combined_exact f checkerText p); [|exact Ranges].
  split; [exact Binary|]. split.
  - exact (conj Call (conj Tail (conj Guard (conj Select (conj Serial (conj Output Phase)))))).
  - exact (conj (conj PLT Symbols) DataOK).
Qed.

Theorem joint_pins f : filePins (jointFile (octet f)) = filePins f.
Proof.
  unfold filePins,slice. apply AguaLELFRequestImage.same_region. intros p Range.
  rewrite Z2Nat.id in Range by lia.
  exact (combined_pins (octet f) checkerText p checker_extent ltac:(lia)).
Qed.

Local Opaque jointFile filePins.

Corollary joint_demo :
  let f := jointFile (fun _ => B 0) in
  Image f /\ JointRun f 4194304 demoStack (W 1) (W 0) (W 3) demoData (fun _ => false) pairInput /\
  Expansion (resizeSample 4194304) f 4194304 demoStack (W 1) (W 3) (W 2) (arena 4194304).
Proof.
  intro f. destruct (joint_image (fun _ => B 0)) as (ImageOK & _ & Ranges).
  exact (conj ImageOK (X64MainJointWitness.demo f Ranges)).
Qed.

Theorem joint_sequential f value input mode rs d :
  Z.of_nat (List.length input) <= 64110976827376 -> jobs mode < 2 ->
  Run (jointFile (octet f)) value input mode rs d
    (fun _ final _ _ l => regs (machine final) RDX <> W 1 ->
      l = sourceLine input (filePins f)).
Proof.
  intros Space Few. rewrite <- (joint_pins f).
  exact (AguaLELFPrintRequest.sequential _ _ _ _ _ _ (proj1 (joint_image _)) Space Few).
Qed.

End AguaLELFJointImage.
Print Assumptions AguaLELFJointImage.joint_image AguaLELFJointImage.joint_exact
  AguaLELFJointImage.joint_pins AguaLELFJointImage.joint_demo
  AguaLELFJointImage.joint_sequential.
