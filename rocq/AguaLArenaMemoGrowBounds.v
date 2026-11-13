(** Successful fixed-width growth guards, together with the existing region
    invariant, imply nonwrapping and physical bounds for the doubled region. *)
From Stdlib Require Import ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLBceArithmetic
  AguaLArenaSlots AguaLArenaMemoLayout AguaLArenaMemoRelation.
Import X64Words X64CompilerBin AguaL AguaLBceArithmetic
  AguaLArenaSlots AguaLArenaMemoLayout AguaLArenaMemoRelation.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaMemoGrowBounds.
Definition MemoRange array m base count :=
  1<=U base /\ 0<U count /\ U base+U count<=U (len64 m (tier0 array))/4.
Local Opaque U W add mul evalBin eqb.
Theorem memo_grow_bounds schema m : MemoRegionOK schema m ->
  eqb (mul (memoCount schema m) (W 2)) (W 0)=false ->
  (U (evalBin BShr (len64 m (tier0 (memoArray schema))) (W 2)) <?
    U (add (add (memoBase schema m) (memoCount schema m)) (mul (memoCount schema m) (W 2))))=false ->
  U (add (memoBase schema m) (memoCount schema m))=U (memoBase schema m)+U (memoCount schema m) /\
  U (mul (memoCount schema m) (W 2))=2*U (memoCount schema m) /\
  MemoRange (memoArray schema) m (add (memoBase schema m) (memoCount schema m)) (mul (memoCount schema m) (W 2)).
Proof.
  intros [Region _] Nonzero Capacity.
  assert (Positive:0<U (memoCount schema m)).
  { pose proof (U_range (memoCount schema m)) as R;apply eqb_false in Nonzero.
    destruct (Z.eq_dec (U (memoCount schema m)) 0) as [Zero|NZ];[|lia].
    exfalso;apply Nonzero;apply U_injective;rewrite mul_unsigned,Zero,zero_unsigned;reflexivity. }
  destruct Region as [Zero|[Base End]];[lia|].
  pose proof (U_range (len64 m (tier0 (memoArray schema)))) as LR.
  assert (Slots:0<=U (len64 m (tier0 (memoArray schema)))/4<4611686018427387904).
  { split;[apply Z.div_pos;lia|apply Z.div_lt_upper_bound;unfold wordModulus in LR;lia]. }
  unfold memoSlots in End.
  assert (NewBase:U (add (memoBase schema m) (memoCount schema m))=U (memoBase schema m)+U (memoCount schema m)).
  { rewrite add_unsigned,Z.mod_small;unfold wordModulus;lia. }
  assert (NewCount:U (mul (memoCount schema m) (W 2))=2*U (memoCount schema m)).
  { rewrite mul_unsigned,two_unsigned,Z.mod_small;unfold wordModulus;lia. }
  assert (NewEnd:U (add (add (memoBase schema m) (memoCount schema m)) (mul (memoCount schema m) (W 2)))=
    U (memoBase schema m)+3*U (memoCount schema m)).
  { rewrite add_unsigned,NewBase,NewCount,Z.mod_small;unfold wordModulus;lia. }
  apply Z.ltb_ge in Capacity;rewrite shr_unsigned,two_unsigned in Capacity.
  change (2 mod 64) with 2 in Capacity.
  rewrite Z.shiftr_div_pow2 in Capacity by lia;change (2^2) with 4 in Capacity.
  rewrite NewEnd in Capacity.
  split;[exact NewBase|split;[exact NewCount|unfold MemoRange;rewrite NewBase,NewCount;lia]].
Qed.
Print Assumptions memo_grow_bounds.
End AguaLArenaMemoGrowBounds.
