(** The real tier layout prevents every growth-setup arithmetic overflow.
    The setup's room comparison therefore checks the mathematical doubled size. *)
From Stdlib Require Import ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaLBceArithmetic.
Import X64Words X64CompilerBin AguaLBceArithmetic.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaGrowArithmetic.
Lemma two_unsigned : U (W 2)=2. Proof. reflexivity. Qed.
Local Opaque U W add mul sub evalBin.
Theorem grow_arithmetic n off len :
  len<2305843009213693952 -> 8<=U n -> U n mod 8=0 ->
  2+U off+2*U n<=len ->
  U (mul n (W 2))=2*U n /\
  U (mul (mul n (W 2)) (W 2))=4*U n /\
  U (add off (W 2))=U off+2 /\
  U (add off (mul (mul n (W 2)) (W 2)))=U off+4*U n /\
  U (sub (W len) (W 2))=len-2 /\
  U (add (add off (W 2)) (mul n (W 2)))=U off+2+2*U n /\
  U (evalBin BShr n (W 2))=U n/4 /\ 8*(U n/4)=2*U n.
Proof.
  intros Len Positive Multiple Layout; pose proof (U_range n) as N; pose proof (U_range off) as Off.
  assert (Double:U (mul n (W 2))=2*U n).
  { rewrite mul_unsigned,two_unsigned,Z.mod_small; unfold wordModulus in *; lia. }
  assert (Quad:U (mul (mul n (W 2)) (W 2))=4*U n).
  { rewrite mul_unsigned,two_unsigned,Double,Z.mod_small; unfold wordModulus in *; lia. }
  assert (Start:U (add off (W 2))=U off+2).
  { rewrite add_unsigned,two_unsigned,Z.mod_small; unfold wordModulus in *; lia. }
  assert (End:U (add off (mul (mul n (W 2)) (W 2)))=U off+4*U n).
  { rewrite add_unsigned,Quad,Z.mod_small; unfold wordModulus in *; lia. }
  assert (Room:U (sub (W len) (W 2))=len-2).
  { rewrite sub_unsigned,two_unsigned,U_W,(Z.mod_small len wordModulus),Z.mod_small; unfold wordModulus in *; lia. }
  assert (Cursor:U (add (add off (W 2)) (mul n (W 2)))=U off+2+2*U n).
  { rewrite add_unsigned,Double,Start,Z.mod_small; unfold wordModulus in *; lia. }
  assert (Count:U (evalBin BShr n (W 2))=U n/4).
  { rewrite shr_unsigned,two_unsigned; change (Z.shiftr (U n) 2=U n/4).
    rewrite Z.shiftr_div_pow2 by lia; reflexivity. }
  assert (Cover:8*(U n/4)=2*U n).
  { apply Z.mod_divide in Multiple; [|lia]; destruct Multiple as [q Eq].
    rewrite Eq; replace (q*8) with ((q*2)*4) by ring; rewrite Z.div_mul by lia; ring. }
  repeat split; assumption.
Qed.
Print Assumptions grow_arithmetic.
End AguaLArenaGrowArithmetic.
