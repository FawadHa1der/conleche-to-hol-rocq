(** Concrete fallback-to-checker file. Assemble the slices with
    X64ELFSparse.overlay, a fold of putSlice over the ambient bytes.
    No ELF loader, checker body or external service is assumed here. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64ELFMapping X64ELFSparse
  X64CallerBytes X64ELFMainCall X64OutputBytes AguaLELFCallerStack
  X64MainReadFallback X64MainReadSize X64MainReadStart X64MainReadRequest
  X64MainReadEOF X64MainGrowCode X64MainReadBack X64MainRegionSetup
  X64MainRegionReturn X64MainLoop X64MainLoopEntry X64MainAdvance X64MainAdvise
  X64MainReadChain X64MainReadStep X64MainGrowCall X64MainGrowWitness
  X64MainLoopChain X64MainRegionDispatch X64MainRegionInput X64MainJointWitness.
Import ListNotations X64Words X64ELFMapping X64ELFSparse
  X64CallerBytes X64ELFMainCall X64OutputBytes AguaLELFCallerStack
  X64MainReadFallback X64MainReadSize X64MainReadStart X64MainReadRequest
  X64MainReadEOF X64MainGrowCode X64MainReadBack X64MainRegionSetup
  X64MainRegionReturn X64MainLoop X64MainLoopEntry X64MainAdvance X64MainAdvise
  X64MainReadChain X64MainReadStep X64MainGrowCall X64MainGrowWitness
  X64MainLoopChain X64MainRegionDispatch X64MainRegionInput X64MainJointWitness.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module X64MainJointRanges.

(** One copy of the read site suffices for both ReadFile and LoopFile.
    hintText already includes the two-byte resume at offset 1494773.
    The next piece starts at 1494775. *)
Definition setupPieces : list piece :=
  [(1493438,AguaLELFCallerStack.savedWord (W regionSize));
   (1493446,AguaLELFCallerStack.savedWord (W 34359738368));
   (1493454,AguaLELFCallerStack.savedWord (W 68719476736));
   (1493478,AguaLELFCallerStack.savedWord (W 180));
   (1494402,fallbackText); (1494420,sizeText); (1494458,startText);
   (1494496,readText); (1494513,signText); (1494539,growText);
   (1494575,countText); (1494583,backText); (1494594,endText);
   (1494601,setupText); (1494642,resultText); (1494656,entryText);
   (1494720,updateText); (1494731,hintText)].

Definition dispatchPieces : list piece :=
  [(1494775,selectText); (1494802,phaseAText); (1494933,serialText);
   (1494948,mainCall); (1495782,returnAccept)].

Definition mainPieces := setupPieces ++ dispatchPieces.
Definition withMain other := File 2711704 (overlay mainPieces other).

Lemma ordered : checkFrom 0 mainPieces = true.
Proof. reflexivity. Qed.

Lemma assembled other : Forall (Present (withMain other)) mainPieces.
Proof.
  apply Forall_forall. intros [a bs] Here.
  destruct (overlay_hit mainPieces 0 other a bs ordered Here) as (Lo & Free & Read).
  unfold room,limit in Free. cbn [fst snd] in Free.
  rewrite !orb_true_iff, !andb_true_iff, !Z.leb_le in Free.
  unfold Present,FileAt. cbn [fst snd].
  split; [exact Lo|]. split.
  - change (a + Z.of_nat (List.length bs) <= 2711704). lia.
  - exact Read.
Qed.

Lemma dispatch_spec f :
  Forall (Present f) dispatchPieces <-> CallerFile f /\ FileAt f 1495782 returnAccept.
Proof.
  unfold dispatchPieces. rewrite !Forall_cons_iff, Forall_nil_iff.
  split.
  - intros (Select & Phase & Serial & Call & Ret & _).
    exact (conj (conj Select (conj Serial (conj Call Phase))) Ret).
  - intros [(Select & Serial & Call & Phase) Ret].
    exact (conj Select (conj Phase (conj Serial (conj Call (conj Ret I))))).
Qed.

Theorem main_spec f : Forall (Present f) mainPieces <-> FileRanges f.
Proof.
  unfold mainPieces. rewrite Forall_app, dispatch_spec.
  unfold setupPieces. rewrite !Forall_cons_iff, Forall_nil_iff.
  split.
  - intros [(Region & Stride & Offset & Slots & Fallback & Size & Start & Read &
      Sign & Grow & Count & Back & EndRead & Setup & Result & Entry & Update & Hint & _)
      [Caller Ret]].
    exact (conj (conj Fallback (conj Size (conj Start Read)))
      (conj (conj (conj (conj Sign (conj Count EndRead)) (conj Back Read)) Grow)
        (conj (conj (conj Setup Region) (conj Result
          (conj (conj Entry (conj Slots (conj Offset Stride)))
            (conj (conj Update Hint) Caller)))) Ret))).
  - intros ((Fallback & Size & Start & Read) &
      (((Sign & Count & EndRead) & Back & _) & Grow) &
      ((Setup & Region) & Result & (Entry & Slots & Offset & Stride) &
        (Update & Hint) & Caller) & Ret).
    split; [|exact (conj Caller Ret)].
    exact (conj Region (conj Stride (conj Offset (conj Slots
      (conj Fallback (conj Size (conj Start (conj Read (conj Sign (conj Grow
      (conj Count (conj Back (conj EndRead (conj Setup (conj Result
      (conj Entry (conj Update (conj Hint I)))))))))))))))))).
Qed.

Theorem file_ranges other : FileRanges (withMain other).
Proof. exact (proj1 (main_spec _) (assembled other)). Qed.

Theorem file_same f p : FileRanges f ->
  octet (withMain (octet f)) p = octet f p.
Proof.
  intro Ranges. exact (overlay_same mainPieces f p (proj2 (main_spec f) Ranges)).
Qed.

Theorem pins_unchanged other p : 12400 <= p < 1454308 ->
  octet (withMain other) p = other p.
Proof. exact (overlay_pins mainPieces 0 other p ordered). Qed.

Definition demoFile := withMain (fun _ => B 0).
Corollary concrete_demo :
  JointRun demoFile 4194304 demoStack (W 1) (W 0) (W 3) demoData (fun _ => false) pairInput /\
  Expansion (resizeSample 4194304) demoFile 4194304 demoStack (W 1) (W 3) (W 2) (arena 4194304).
Proof. exact (X64MainJointWitness.demo demoFile (file_ranges _)). Qed.

End X64MainJointRanges.
Print Assumptions X64MainJointRanges.main_spec X64MainJointRanges.file_ranges
  X64MainJointRanges.file_same X64MainJointRanges.pins_unchanged
  X64MainJointRanges.concrete_demo.
