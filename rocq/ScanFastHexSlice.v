(** The source's unchecked byte lookahead has a zero default.  Incomplete
    hexadecimal escapes therefore fail rather than reading past the body. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import ScanTypes Scan ScanCursor ScanEscapeStepFacts ScanFastHexWord.
Import ListNotations ScanTypes.
Unset Implicit Arguments.
Open Scope nat_scope.
Module ScanFastHexSlice.

Definition listHex3 a b c : option nat :=
  match Scan.hexVal a,Scan.hexVal b,Scan.hexVal c with
  | Some a,Some b,Some c => Some (a*256+b*16+c)
  | _,_,_ => None
  end.

Lemma pack3_refines a b c :
  match ScanFastHexWord.hexVal a,ScanFastHexWord.hexVal b,ScanFastHexWord.hexVal c with
  | Some a,Some b,Some c => Some (ScanFastHexWord.pack3 a b c)
  | _,_,_ => None
  end = option_map Z.of_nat (listHex3 a b c).
Proof.
  rewrite !ScanFastHexWord.hexVal_refines; unfold listHex3.
  destruct (Scan.hexVal a) as [va|] eqn:A; [|reflexivity].
  destruct (Scan.hexVal b) as [vb|] eqn:B; [|reflexivity].
  destruct (Scan.hexVal c) as [vc|] eqn:C; [|reflexivity].
  cbn [option_map]. pose proof (ScanEscapeStepFacts.hexVal_bound a A).
  pose proof (ScanEscapeStepFacts.hexVal_bound b B).
  pose proof (ScanEscapeStepFacts.hexVal_bound c C).
  rewrite ScanFastHexWord.pack3_exact by lia.
  rewrite !Nat2Z.inj_add,!Nat2Z.inj_mul; reflexivity.
Qed.

Lemma pack4_refines a b c d :
  match ScanFastHexWord.hexVal a,ScanFastHexWord.hexVal b,ScanFastHexWord.hexVal c,
      ScanFastHexWord.hexVal d with
  | Some a,Some b,Some c,Some d => Some (ScanFastHexWord.pack4 a b c d)
  | _,_,_,_ => None
  end = option_map Z.of_nat (Scan.hex4 a b c d).
Proof.
  rewrite !ScanFastHexWord.hexVal_refines; unfold Scan.hex4.
  destruct (Scan.hexVal a) as [va|] eqn:A; [|reflexivity].
  destruct (Scan.hexVal b) as [vb|] eqn:B; [|reflexivity].
  destruct (Scan.hexVal c) as [vc|] eqn:C; [|reflexivity].
  destruct (Scan.hexVal d) as [vd|] eqn:D; [|reflexivity].
  cbn [option_map]. pose proof (ScanEscapeStepFacts.hexVal_bound a A).
  pose proof (ScanEscapeStepFacts.hexVal_bound b B).
  pose proof (ScanEscapeStepFacts.hexVal_bound c C).
  pose proof (ScanEscapeStepFacts.hexVal_bound d D).
  rewrite ScanFastHexWord.pack4_exact by lia.
  rewrite !Nat2Z.inj_add,!Nat2Z.inj_mul; reflexivity.
Qed.

Lemma byteAt_suffix b j k : ScanCursor.byteAt b (j+k) = nth k (skipn j b) 0.
Proof.
  revert b; induction j as [|j IH]; intros [|x b]; cbn [ScanCursor.byteAt skipn Nat.add nth].
  - destruct k; reflexivity.
  - reflexivity.
  - destruct k; reflexivity.
  - apply IH.
Qed.

Theorem hex3_suffix b j : ScanFastHexWord.hex3 b j =
  match skipn j b with
  | a::c::d::_ => option_map Z.of_nat (listHex3 a c d)
  | _ => None
  end.
Proof.
  unfold ScanFastHexWord.hex3; rewrite pack3_refines.
  replace j with (j+0) at 1 by lia.
  replace (j+1+1) with (j+2) by lia.
  rewrite !(byteAt_suffix b j).
  destruct (skipn j b) as [|a [|c [|d rest]]]; cbn [nth]; try reflexivity.
  all: unfold listHex3.
  all: change (Scan.hexVal 0) with (@None nat).
  all: repeat match goal with |- context [Scan.hexVal ?x] => destruct (Scan.hexVal x) end; reflexivity.
Qed.

Theorem hex4_suffix b j : ScanFastHexWord.hex4 b j =
  match skipn j b with
  | a::c::d::e::_ => option_map Z.of_nat (Scan.hex4 a c d e)
  | _ => None
  end.
Proof.
  unfold ScanFastHexWord.hex4; rewrite pack4_refines.
  replace j with (j+0) at 1 by lia.
  replace (j+1+1+1) with (j+3) by lia.
  replace (j+1+1) with (j+2) by lia.
  rewrite !(byteAt_suffix b j).
  destruct (skipn j b) as [|a [|c [|d [|e rest]]]]; cbn [nth]; try reflexivity.
  all: unfold Scan.hex4.
  all: change (Scan.hexVal 0) with (@None nat).
  all: repeat match goal with |- context [Scan.hexVal ?x] => destruct (Scan.hexVal x) end; reflexivity.
Qed.

End ScanFastHexSlice.
Print Assumptions ScanFastHexSlice.hex3_suffix.
Print Assumptions ScanFastHexSlice.hex4_suffix.
