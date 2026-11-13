(** The source memo finder caps its default size before subtraction. This
    is exactly MemoLib's model, including zero-length and boundary cases. *)
From Stdlib Require Import ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLArenaSlots AguaLArenaMemoLayout.
Import X64Words X64CompilerBin AguaL AguaLArenaSlots AguaLArenaMemoLayout.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaMemoDefault.
Local Opaque U W evalBin add sub mul.
Lemma memo_default_alt l : defaultCount l=
  let n:=evalBin BShr l (W 2) in
  if 16384<?U n then W 16384 else sub n (if 0<?U n then W 1 else W 0).
Proof.
  unfold defaultCount;set (n:=evalBin BShr l (W 2));pose proof (U_range n) as Range.
  destruct (0<?U n) eqn:Positive.
  - apply Z.ltb_lt in Positive.
    assert (Usable:U (sub n (W 1))=U n-1).
    { rewrite sub_unsigned,one_unsigned,Z.mod_small by lia;reflexivity. }
    rewrite Usable;destruct (16384<?U n-1) eqn:First;destruct (16384<?U n) eqn:Second;try reflexivity.
    + apply Z.ltb_lt in First;apply Z.ltb_ge in Second;lia.
    + apply Z.ltb_ge in First;apply Z.ltb_lt in Second;apply U_injective;rewrite Usable,cap_unsigned;lia.
  - apply Z.ltb_ge in Positive;assert (Zero:U n=0) by lia.
    assert (Usable:U (sub n (W 0))=0).
    { rewrite sub_unsigned,zero_unsigned,Zero;reflexivity. }
    rewrite Usable,Zero;reflexivity.
Qed.
Print Assumptions memo_default_alt.
End AguaLArenaMemoDefault.
