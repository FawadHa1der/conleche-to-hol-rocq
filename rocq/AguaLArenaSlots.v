(** Actual arena slot layout, generation base, Lemire home index and linear
    probing step from SlotGrow/SlotGrowSpec. *)
From Stdlib Require Import ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLArenaMemory AguaLArenaSchema.
Import X64Words X64CompilerBin AguaL AguaLArenaMemory AguaLArenaSchema.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaSlots.
Definition slotCount sa m t := add (readWord m (tierA sa t) (W 0)) (W 8).
Definition slotOffset sa m t := readWord m (tierA sa t) (W 1).
Definition slotStart sa m t := add (slotOffset sa m t) (W 2).
Definition slotBase m t := mul (readWord m (tier0 1) (W 62)) t.
Definition slotDecode v base := if U v<=?U base then W 0 else sub v base.
Definition slotAddress sa m t j := add (slotStart sa m t) (mul j (W 2)).
Definition slotValue s m t j := slotDecode
  (readWord m (tierA (slotArray s) t) (slotAddress (slotArray s) m t j)) (slotBase m t).
Definition slotKey s m t j := readWord m (tierA (slotArray s) t)
  (add (slotAddress (slotArray s) m t j) (W 1)).
Definition golden := W 11400714819323198485.
Definition home h n :=
  let mixed:=evalBin BXor (mul h golden) (evalBin BShr (mul h golden) (W 32)) in
  evalBin BMulHi mixed n.
Definition probeNext n x := let next:=add x (W 1) in mul next (if U next<?U n then W 1 else W 0).
Fixpoint walk n x steps := match steps with O=>x | Datatypes.S k=>probeNext n (walk n x k) end.

Lemma slot_decode_zero base : slotDecode (W 0) base=W 0.
Proof.
  unfold slotDecode; change (U (W 0)) with 0.
  rewrite (proj2 (Z.leb_le 0 (U base)) (proj1 (U_range base))); reflexivity.
Qed.
Lemma one_unsigned : U (W 1)=1.
Proof. reflexivity. Qed.
Lemma zero_unsigned : U (W 0)=0.
Proof. reflexivity. Qed.
Local Opaque U W.
Theorem home_bounded h n : 0<U n -> U (home h n)<U n.
Proof.
  intro Positive; unfold home; cbn [evalBin].
  set (mix:=W (Z.lxor (U (mul h golden)) (U (W (Z.shiftr (U (mul h golden)) (U (W 32) mod 64)))))).
  assert (Range:0<=U mix<wordModulus) by apply U_range.
  assert (NRange:0<=U n<wordModulus) by apply U_range.
  assert (Product:0<=U mix*U n/wordModulus<U n).
  { split; [apply Z.div_pos; unfold wordModulus in *; nia|].
    apply Z.div_lt_upper_bound; unfold wordModulus in *; nia. }
  change (U (W (U mix*U n/wordModulus))<U n).
  rewrite U_W,Z.mod_small by lia; exact (proj2 Product).
Qed.
Theorem probe_next_bounded n x : U x<U n -> U (probeNext n x)<U n.
Proof.
  intro Index; pose proof (U_range x) as X; pose proof (U_range n) as N.
  assert (Next:U (add x (W 1))=U x+1).
  { rewrite add_unsigned,one_unsigned,Z.mod_small; [reflexivity|lia]. }
  unfold probeNext; destruct (U (add x (W 1))<?U n) eqn:Inside.
  - apply Z.ltb_lt in Inside; rewrite mul_unsigned,one_unsigned,Z.mul_1_r,Z.mod_small;
      [exact Inside|apply U_range].
  - rewrite mul_unsigned,zero_unsigned,Z.mul_0_r,Z.mod_0_l by (unfold wordModulus; lia); lia.
Qed.
Theorem walk_bounded n x steps : U x<U n -> U (walk n x steps)<U n.
Proof. intro Inside; induction steps; [exact Inside|cbn [walk]; apply probe_next_bounded,IHsteps]. Qed.
Print Assumptions home_bounded.
Print Assumptions walk_bounded.
End AguaLArenaSlots.
