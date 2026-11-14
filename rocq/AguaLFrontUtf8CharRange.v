(** Successful scalar decoding returns a nonnegative Unicode value and
    consumes between one and four bytes actually present in the window. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import AguaLFrontUtf8CharScalar.
Import ListNotations AguaLFrontUtf8CharScalar.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontUtf8CharRange.
Theorem char_scalar_range input cp size : charScalar input=Some(cp,size) ->
  0<=cp<1114112 /\ 1<=size<=4 /\ size<=Z.of_nat(List.length input).
Proof.
  intro Run;unfold charScalar in Run.
  repeat first[progress cbn[charScalar]in Run
    |match type of Run with context[match ?xs with []=>_|_::_=>_ end]=>destruct xs eqn:? end
    |match type of Run with context[if ?test then _ else _]=>destruct test eqn:? end
    |discriminate].
  all:injection Run as CP Size;subst cp size;unfold value2,value3,value4 in *.
  all:repeat match goal with
    | H:Z.ltb _ _=true|-_=>apply Z.ltb_lt in H
    | H:Z.ltb _ _=false|-_=>apply Z.ltb_ge in H
    | H:Z.leb _ _=true|-_=>apply Z.leb_le in H
    | H:Z.leb _ _=false|-_=>apply Z.leb_gt in H
    | H:orb _ _=false|-_=>apply orb_false_iff in H;destruct H
    end.
  all:repeat match goal with|-context[?x mod ?d]=>
    let R:=fresh "Range" in pose proof(Z.mod_pos_bound x d ltac:(lia))as R;
    let v:=fresh "digit" in remember(x mod d)as v in * end.
  all:cbn[List.length]in *;lia.
Qed.
Print Assumptions char_scalar_range.
End AguaLFrontUtf8CharRange.
