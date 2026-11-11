(** Exact memo header/default-region observations from Arena/MemoLib.lean. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLBceArithmetic
  AguaLArenaMemory AguaLArenaSlots.
Import ListNotations X64Words X64CompilerBin AguaL AguaLBceArithmetic AguaLArenaMemory AguaLArenaSlots.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaMemoLayout.
Record memoSchema := MemoSchema { memoArray:nat; memoControl:word }.
Definition memoStamp s m := add (readWord m (tier0 1) (memoControl s)) (W 1).
Definition defaultCount l :=
  let n:=evalBin BShr l (W 2) in
  let usable:=sub n (if 0<?U n then W 1 else W 0) in
  if 16384<?U usable then W 16384 else usable.
Definition memoBase s m := if eqb (readWord m (tier0 (memoArray s)) (W 0)) (memoStamp s m)
  then readWord m (tier0 (memoArray s)) (W 1) else W 1.
Definition memoCount s m := if eqb (readWord m (tier0 (memoArray s)) (W 0)) (memoStamp s m)
  then readWord m (tier0 (memoArray s)) (W 2) else defaultCount (len64 m (tier0 (memoArray s))).
Definition memoSlots s m := U (len64 m (tier0 (memoArray s)))/4.
Definition memoSlotStamp s m j := readWord m (tier0 (memoArray s)) (mul j (W 4)).
Definition memoKey1 s m j := readWord m (tier0 (memoArray s)) (add (mul j (W 4)) (W 1)).
Definition memoKey2 s m j := readWord m (tier0 (memoArray s)) (add (mul j (W 4)) (W 2)).
Definition memoValue s m j := readWord m (tier0 (memoArray s)) (add (mul j (W 4)) (W 3)).
Definition memoHome k1 k2 n := evalBin BMulHi (mul (add k1 (mul k2 golden)) golden) n.
Definition memoRun b n k1 k2 steps := add b (walk n (memoHome k1 k2 n) steps).
Definition InRegion b n j := U b<=U j /\ U j<U b+U n.
Lemma two_unsigned : U (W 2)=2. Proof. reflexivity. Qed.
Lemma cap_unsigned : U (W 16384)=16384. Proof. reflexivity. Qed.
Lemma zero_add_one : add (W 0) (W 1)=W 1. Proof. reflexivity. Qed.
Lemma zero_one_eq : eqb (W 0) (W 1)=false. Proof. reflexivity. Qed.
Local Opaque U W evalBin add sub mul.
Theorem default_count_bounds l :
  U (defaultCount l)=0 \/ (1+U (defaultCount l)<=U l/4 /\ U (defaultCount l)<=16384).
Proof.
  assert (Shift:U (evalBin BShr l (W 2))=U l/4).
  { rewrite shr_unsigned,two_unsigned; change (Z.shiftr (U l) 2=U l/4).
    rewrite Z.shiftr_div_pow2 by lia; reflexivity. }
  pose proof (U_range l) as LR.
  assert (Div:0<=U l/4<wordModulus) by (unfold wordModulus in *; split; [apply Z.div_pos; lia|apply Z.div_lt_upper_bound; lia]).
  unfold defaultCount; rewrite Shift; destruct (0<?U l/4) eqn:Positive.
  - apply Z.ltb_lt in Positive.
    assert (Usable:U (sub (evalBin BShr l (W 2)) (W 1))=U l/4-1).
    { rewrite sub_unsigned,Shift,one_unsigned,Z.mod_small by lia; reflexivity. }
    rewrite Usable; destruct (16384<?U l/4-1) eqn:Cap.
    + apply Z.ltb_lt in Cap; right; rewrite cap_unsigned; lia.
    + apply Z.ltb_ge in Cap; rewrite Usable; right; lia.
  - apply Z.ltb_ge in Positive.
    assert (Usable:U (sub (evalBin BShr l (W 2)) (W 0))=0).
    { rewrite sub_unsigned,Shift,zero_unsigned; replace (U l/4-0) with 0 by lia.
      rewrite Z.mod_0_l by (unfold wordModulus; lia); reflexivity. }
    rewrite Usable; cbn [Z.ltb]; left; exact Usable.
Qed.
Lemma memo_zero_header s m : (forall x,readWord m (tier0 1) x=W 0) ->
  (forall x,readWord m (tier0 (memoArray s)) x=W 0) ->
  memoStamp s m=W 1 /\ memoBase s m=W 1 /\
  memoCount s m=defaultCount (len64 m (tier0 (memoArray s))).
Proof. intros Ctl Arr; unfold memoBase,memoCount,memoStamp; rewrite Ctl,zero_add_one,Arr,zero_one_eq; auto. Qed.
Print Assumptions default_count_bounds.
End AguaLArenaMemoLayout.
