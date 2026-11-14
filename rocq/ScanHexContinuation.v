(** Three- versus four-nibble source parsing for a Dxxx continuation. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import ScanTypes Scan ScanEscapeStepFacts ScanFastHexSlice.
Import ListNotations ScanTypes.
Open Scope nat_scope.
Set Implicit Arguments.
Module ScanHexContinuation.

Lemma hex3_bound a b c w : ScanFastHexSlice.listHex3 a b c = Some w -> w < 4096.
Proof.
  unfold ScanFastHexSlice.listHex3.
  destruct (Scan.hexVal a) as [va|] eqn:A; [|discriminate].
  destruct (Scan.hexVal b) as [vb|] eqn:B; [|discriminate].
  destruct (Scan.hexVal c) as [vc|] eqn:C; [|discriminate].
  intro E; injection E as E; subst w.
  pose proof (ScanEscapeStepFacts.hexVal_bound a A).
  pose proof (ScanEscapeStepFacts.hexVal_bound b B).
  pose proof (ScanEscapeStepFacts.hexVal_bound c C); lia.
Qed.

Theorem hex4_D a b c d : (a=100 \/ a=68) ->
  Scan.hex4 a b c d = option_map (fun w => 13*4096+w) (ScanFastHexSlice.listHex3 b c d).
Proof.
  intros [E|E]; subst a; unfold Scan.hex4,ScanFastHexSlice.listHex3;
    change (Scan.hexVal 100) with (Some 13) || change (Scan.hexVal 68) with (Some 13).
  all: destruct (Scan.hexVal b) as [vb|]; [|reflexivity].
  all: destruct (Scan.hexVal c) as [vc|]; [|reflexivity].
  all: destruct (Scan.hexVal d) as [vd|]; [|reflexivity].
  all: cbn [option_map]; f_equal; lia.
Qed.

Lemma continuation_threshold w : (56320 <=? 13*4096+w) = (3072 <=? w).
Proof.
  change ((55*1024 <=? 13*4096+w) = (3072 <=? w)).
  destruct (55*1024 <=? 13*4096+w) eqn:L; destruct (3072 <=? w) eqn:R;
    try reflexivity; apply Nat.leb_le in L || apply Nat.leb_gt in L;
    apply Nat.leb_le in R || apply Nat.leb_gt in R; lia.
Qed.

Lemma continuation_low_bits w : (13*4096+w) mod 1024 = w mod 1024.
Proof.
  rewrite Nat.add_mod by lia.
  change ((0+w mod 1024) mod 1024 = w mod 1024).
  cbn [Nat.add]; apply Nat.mod_mod; lia.
Qed.

End ScanHexContinuation.
Print Assumptions ScanHexContinuation.hex4_D.
Print Assumptions ScanHexContinuation.continuation_threshold.
