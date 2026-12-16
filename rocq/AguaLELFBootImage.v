(** A single image for the entry, two-argument path, buffered input,
    checker, output and return. Only the six new file slices are
    added to the prior combined reconstruction. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64ELFMapping X64ELFContent X64ELFSparse
  X64ELFRequestPieces X64CallerBytes X64MainJointRanges X64MainJointRequest
  X64MainJointWitness X64MainPrologue X64MainArgv X64MainArgvBranch
  X64MainStrtol X64MainFstat AguaLCheckerImage AguaLELFWholeImage
  AguaLELFPrintRequest AguaLELFRequestImage.
Import ListNotations X64Words X64ELFMapping X64ELFContent X64ELFSparse
  X64ELFRequestPieces X64CallerBytes X64MainJointRanges X64MainJointRequest
  X64MainJointWitness X64MainPrologue X64MainArgv X64MainArgvBranch
  X64MainStrtol X64MainFstat AguaLCheckerImage AguaLELFWholeImage
  AguaLELFPrintRequest AguaLELFRequestImage.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module AguaLELFBootImage.

Definition extra : list piece :=
  [(3764,jobsText); (1494160,prologue); (1494177,argvText);
   (1494215,optionText); (1494240,pathText); (1494282,statText)].
Definition startup := extra ++ X64MainJointRequest.combined.
Definition InitialCode f :=
  FileAt f 3764 jobsText /\ FileAt f 1494160 prologue /\
  FileAt f 1494177 argvText /\ FileAt f 1494215 optionText /\
  FileAt f 1494240 pathText /\ FileAt f 1494282 statText.
Definition executable other := rebuild startup other checkerText.

Lemma startup_layout : X64ELFSparse.checked startup = true.
Proof. vm_compute. reflexivity. Qed.

Lemma sections f : Forall (Present f) extra <-> InitialCode f.
Proof.
  unfold extra. rewrite !Forall_cons_iff, Forall_nil_iff.
  split.
  - intros (J & P & A & O & F & S & _). exact (conj J (conj P (conj A (conj O (conj F S))))).
  - intros (J & P & A & O & F & S). exact (conj J (conj P (conj A (conj O (conj F (conj S I)))))).
Qed.

Local Opaque checkerText.
Theorem image other :
  let f := executable other in
  Image f /\ InitialCode f /\ FileRanges f /\ FileAt f 1494802 phaseAText.
Proof.
  intro f. pose proof (rebuild_correct startup other checkerText startup_layout checker_extent) as All.
  change (Forall (Present f) (extra ++ (setupPieces ++ X64ELFRequestPieces.pieces))) in All.
  rewrite Forall_app, sections, Forall_app, X64ELFRequestPieces.pieces_spec in All.
  destruct All as (Start & Stores & Calls & [PLT Symbols] & DataOK).
  pose proof (shared_ranges _ Stores Calls) as Ranges.
  destruct Calls as (Call & Tail & Guard & Select & Serial & Output & Phase).
  split; [|exact (conj Start (conj Ranges Phase))]. split.
  - constructor; [unfold f,executable,rebuild; apply checker_slices; exact checker_extent|
      exact Call|exact Tail|exact Guard].
  - exact (conj Select (conj Serial (conj Output (conj PLT (conj Symbols DataOK))))).
Qed.

Theorem same f p :
  Image f -> InitialCode f -> FileRanges f -> FileAt f 1494802 phaseAText ->
  octet (executable (octet f)) p = octet f p.
Proof.
  intros ([Binary Call Tail Guard] & Select & Serial & Output & PLT & Symbols & DataOK)
    Start Ranges Phase.
  apply (rebuild_same startup f checkerText p Binary).
  change (Forall (Present f) (extra ++ (setupPieces ++ X64ELFRequestPieces.pieces))).
  rewrite Forall_app, sections, Forall_app, X64ELFRequestPieces.pieces_spec.
  pose proof (proj2 (main_spec f) Ranges) as All.
  unfold mainPieces in All. rewrite Forall_app in All.
  split; [exact Start|]. split; [exact (proj1 All)|]. split.
  - exact (conj Call (conj Tail (conj Guard (conj Select (conj Serial (conj Output Phase)))))).
  - exact (conj (conj PLT Symbols) DataOK).
Qed.

Theorem pins f : filePins (executable (octet f)) = filePins f.
Proof.
  unfold filePins,slice. apply AguaLELFRequestImage.same_region. intros p Range.
  rewrite Z2Nat.id in Range by lia.
  exact (rebuild_pins startup (octet f) checkerText p startup_layout checker_extent ltac:(lia)).
Qed.

End AguaLELFBootImage.
Print Assumptions AguaLELFBootImage.startup_layout AguaLELFBootImage.image
  AguaLELFBootImage.same AguaLELFBootImage.pins.
