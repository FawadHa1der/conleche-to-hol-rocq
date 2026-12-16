(** The nine binary arithmetic primitives, exponentiation and the
    recursive pool copy do not change either high slice table. Stores
    to array zero and cursor publication preserve these same rows. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaPool AguaLArenaSchemaArrays AguaLProtectedArray AguaLProtectedControlCell
  AguaLPendingHighRows
  AguaCheckerSourceProgram AguaLPendingPoolSites AguaLEnvPromoteCv.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaPool AguaLArenaSchemaArrays AguaLProtectedArray AguaLProtectedControlCell
  AguaLPendingHighRows.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingHighFrame.
Local Notation P := AguaCheckerSourceProgram.

Module Sites := AguaLPendingPoolSites.
Definition plain f := Sites.binary f || String.eqb f "nat_pow".
Definition callee f := plain f || Sites.helpers f || existsb (String.eqb f)
  ["add_carry";"mac_hi";"nat_limb";"nat_trim";"sub_borrow"].
Definition checked c :=
  arrayProgramSafeb (recordArray (constructorSchema c)) callee P = true /\
  controlProgramSafeb (add (countAddress (constructorSchema c)) (W 1)) callee P = true.
Lemma lists : checked CLevels.
Proof. split; vm_compute; reflexivity. Qed.
Lemma lits : checked CLit.
Proof. split; vm_compute; reflexivity. Qed.

Local Opaque AguaCheckerSourceProgram exec invoke run W U add.
Lemma table c k f args s vs t :
  checked c -> callee f = true ->
  invoke P (exec P k) f args s = Ok (vs,t) -> Same c (heap s) (heap t).
Proof.
  intros [Arrays Control] Allowed Run. split.
  - exact (call_control_preserved _ callee P k _ _ _ _ _
      (control_program_closed _ _ _ Control) Allowed Run).
  - intros i j. unfold field,readWord.
    rewrite (call_array_preserved _ callee P k _ _ _ _ _
      (array_program_closed _ _ _ Arrays) Allowed Run
      (tierA (recordArray (constructorSchema c)) (W 1)) eq_refl). reflexivity.
Qed.
Lemma call k f args s vs t :
  callee f = true ->
  invoke P (exec P k) f args s = Ok (vs,t) -> Rows (heap s) (heap t).
Proof.
  intros Good Run. exact (conj (table _ _ _ _ _ _ _ lists Good Run)
    (table _ _ _ _ _ _ _ lits Good Run)).
Qed.
Lemma returned k f args m vs t :
  callee f = true -> run P k f args m = Ok (vs,t) -> Rows m t.
Proof.
  intros Good Run. exact (call k f args _ _ _ Good
    (AguaLEnvPromoteCv.from_run _ _ _ _ _ _ Run)).
Qed.

Lemma same_trans c m t u : Same c m t -> Same c t u -> Same c m u.
Proof.
  intros [A B] [D E]. split; [exact (eq_trans D A)|].
  intros i j. exact (eq_trans (E i j) (B i j)).
Qed.
Lemma chain m t u : Rows m t -> Rows t u -> Rows m u.
Proof.
  intros [A B] [C D]. exact (conj (same_trans _ _ _ _ A C) (same_trans _ _ _ _ B D)).
Qed.
Lemma pool m x v : Rows m (poolStore m x v).
Proof.
  unfold poolStore. split; split.
  all: intros; first [unfold count|unfold field]; apply read_word_set64_other;
    intro E; apply (f_equal arr) in E; discriminate.
Qed.
Lemma publish m v : Rows m (set64 m (tier0 1) (W 0) v).
Proof.
  split; split.
  all: first [unfold count; apply read_word_set64_index; discriminate|
    intros i j; unfold field; apply read_word_set64_other; discriminate].
Qed.
Lemma cursor m v : bound (W 0) (words m (tier0 1)) = true ->
  poolTop (set64 m (tier0 1) (W 0) v) = v.
Proof.
  intro Room. unfold poolTop. rewrite read_word_set64,tier_eq_refl,X64Words.eqb_refl,Room.
  reflexivity.
Qed.
Lemma one m v : Rows m
  (set64 (poolStore m (poolTop m) v) (tier0 1) (W 0) (add (poolTop m) (W 1))).
Proof. exact (chain _ _ _ (pool _ _ _) (publish _ _ _)). Qed.
End AguaLPendingHighFrame.
