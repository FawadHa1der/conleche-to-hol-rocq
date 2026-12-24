(** Every chunking of each byte string produces exactly the stated theorem
    record. The 64-bit width is bounded symbolically. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import Syntax Frontend ExportLocated ExportByteLines
  ExportFastDriver ExportFastChunks ProbeBytes ProbeMeaning.
Import ListNotations ProbeBytes ProbeMeaning.
Unset Implicit Arguments.
Module ProbeParse.
Definition expected z : StateD :=
  match ExportByteLines.parseLines StateD_init (wire z) 0 with
  | inr st => st
  | inl _ => StateD_init
  end.
Theorem parsed z :
  ExportByteLines.parseLines StateD_init (wire z) 0 = inr (expected z).
Proof. destruct z; vm_compute; reflexivity. Qed.
Theorem exact_records z : st_decls (expected z) = [record z].
Proof. destruct z; vm_compute; reflexivity. Qed.
Theorem bounded z : length (wire z) < ExportLocated.addressSpace.
Proof.
  assert (small : (length (wire z) <? Nat.pow 2 10) = true)
    by (destruct z; vm_compute; reflexivity).
  apply Nat.ltb_lt in small. unfold ExportLocated.addressSpace.
  apply (Nat.lt_le_trans _ (Nat.pow 2 10)); [exact small | apply Nat.pow_le_mono_r; lia].
Qed.
Theorem octets z : Forall (fun c => c < 256) (wire z).
Proof.
  assert (all : forallb (fun c => c <? 256) (wire z) = true)
    by (destruct z; vm_compute; reflexivity).
  apply Forall_forall. intros c hc. apply Nat.ltb_lt.
  exact ((proj1 (@forallb_forall nat (fun c => c <? 256) (wire z))) all c hc).
Qed.
Local Opaque wire expected ExportLocated.addressSpace.
Theorem fast z chunks : concatBytes chunks = wire z ->
  ExportFastDriver.parseChunks chunks = inr (expected z).
Proof.
  intros same.
  assert (positive : 0 < ExportLocated.addressSpace).
  { apply (Nat.le_lt_trans _ (length (wire z))); [apply Nat.le_0_l | exact (bounded z)]. }
  assert (valid : Forall (fun c => c < 256) (concatBytes chunks)).
  { rewrite same. exact (octets z). }
  apply (proj2 (ExportFastChunks.accepted ExportLocated.addressSpace chunks (expected z) positive valid)).
  rewrite same. split; [exact (bounded z) | exact (parsed z)].
Qed.
End ProbeParse.
Print Assumptions ProbeParse.parsed.
Print Assumptions ProbeParse.exact_records.
Print Assumptions ProbeParse.bounded.
Print Assumptions ProbeParse.octets.
Print Assumptions ProbeParse.fast.
