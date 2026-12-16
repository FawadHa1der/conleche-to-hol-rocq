(** One sparse reconstruction for the setup and output proofs.
    Do not repeat the four shared caller sites, or the return byte
    at offset 51 of outputText. The checker text stays symbolic. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64ELFMapping X64ELFContent X64ELFSparse
  X64ELFRequestPieces X64CallerBytes X64OutputBytes X64PLTImage
  X64PLTSymbols X64OutputData X64MainGrowWitness X64MainJointWitness X64MainJointRanges.
Import ListNotations X64Words X64ELFMapping X64ELFContent X64ELFSparse
  X64ELFRequestPieces X64CallerBytes X64OutputBytes X64PLTImage
  X64PLTSymbols X64OutputData X64MainGrowWitness X64MainJointWitness X64MainJointRanges.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module X64MainJointRequest.

Definition combined := setupPieces ++ X64ELFRequestPieces.pieces.
Definition requestFile other text := rebuild combined other text.

Lemma combined_layout : checked combined = true.
Proof. vm_compute. reflexivity. Qed.

Lemma output_ret f : FileAt f 1495731 outputText -> FileAt f 1495782 returnAccept.
Proof.
  intros (_ & Upper & Read). rewrite output_size in Upper.
  split; [lia|]. split.
  - change (1495782 + 1 <= extent f). lia.
  - intros [|i] v Hit.
    + cbn [returnAccept nth_error] in Hit. injection Hit as Eq. subst v.
      exact (Read 51%nat (B 195) eq_refl).
    + destruct i; discriminate Hit.
Qed.

Lemma shared_ranges f : Forall (Present f) setupPieces -> CodeAt f -> FileRanges f.
Proof.
  intros Prefix (Call & _ & _ & Select & Serial & Output & Phase).
  apply (proj1 (main_spec f)). unfold mainPieces. rewrite Forall_app, dispatch_spec.
  exact (conj Prefix (conj (conj Select (conj Serial (conj Call Phase)))
    (output_ret f Output))).
Qed.

Definition SharedImage f text :=
  CheckerFile f text /\ CodeAt f /\ (PLTFile f /\ SymbolFile f) /\ DataFile f.

Theorem combined_image other text :
  Z.of_nat (List.length text) = 1132694 ->
  SharedImage (requestFile other text) text /\ FileRanges (requestFile other text).
Proof.
  intro Size.
  pose proof (rebuild_correct combined other text combined_layout Size) as Good.
  change (Forall (Present (requestFile other text))
    (setupPieces ++ X64ELFRequestPieces.pieces)) in Good.
  rewrite Forall_app, X64ELFRequestPieces.pieces_spec in Good.
  destruct Good as [Prefix [Code Rest]].
  split.
  - split; [apply checker_slices; exact Size|exact (conj Code Rest)].
  - exact (shared_ranges _ Prefix Code).
Qed.

Theorem combined_exact f text p :
  SharedImage f text -> FileRanges f ->
  octet (requestFile (octet f) text) p = octet f p.
Proof.
  intros [Binary Request] Ranges.
  apply (rebuild_same combined f text p Binary).
  unfold combined. rewrite Forall_app, X64ELFRequestPieces.pieces_spec.
  split; [|exact Request].
  pose proof (proj2 (main_spec f) Ranges) as All.
  unfold mainPieces in All. rewrite Forall_app in All. exact (proj1 All).
Qed.

Theorem combined_pins other text p :
  Z.of_nat (List.length text) = 1132694 -> 12400 <= p < 1454308 ->
  octet (requestFile other text) p = other p.
Proof. exact (rebuild_pins combined other text p combined_layout). Qed.

Theorem combined_demo other text :
  Z.of_nat (List.length text) = 1132694 ->
  let f := requestFile other text in
  SharedImage f text /\
  JointRun f 4194304 demoStack (W 1) (W 0) (W 3) demoData (fun _ => false) pairInput /\
  Expansion (resizeSample 4194304) f 4194304 demoStack (W 1) (W 3) (W 2) (arena 4194304).
Proof.
  intros Size f.
  destruct (combined_image other text Size) as [Image Ranges].
  exact (conj Image (X64MainJointWitness.demo f Ranges)).
Qed.

End X64MainJointRequest.
Print Assumptions X64MainJointRequest.combined_layout X64MainJointRequest.combined_image
  X64MainJointRequest.combined_exact X64MainJointRequest.combined_pins
  X64MainJointRequest.combined_demo.
