(** Ordered reserved-pin evidence yields the concrete cell for any position. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import Syntax X64Words AguaL AguaLRomNamePins AguaLRomNamesPins AguaLPinVectorCompose.
Import ListNotations X64Words AguaL AguaLRomNamePins AguaLRomNamesPins.
Unset Implicit Arguments.
Module AguaLRomNamesAt.
Fixpoint advance base position:=match position with
 |Datatypes.O=>base|Datatypes.S position=>advance(add base(W 1))position end.
Theorem advance_add base position:advance base position=add base(W(Z.of_nat position)).
Proof.
 revert base;induction position as[|position IH];intro base.
 - cbn[advance];rewrite add_zero;reflexivity.
 - cbn[advance];rewrite IH,add_assoc.
   change(add base(add(W(Z.of_nat 1))(W(Z.of_nat position)))=add base(W(Z.of_nat(Datatypes.S position)))).
   rewrite AguaLPinVectorCompose.natural_add;reflexivity.
Qed.
Theorem at_position m base names position name:
 NamesPinned m base names->nth_error names position=Some name->
 NamePinAt m(add base(W(Z.of_nat position)))name.
Proof.
 rewrite <-advance_add;revert base position.
 induction names as[|first rest IH];intros base position Pinned Found;destruct position as[|position];try discriminate.
 - injection Found as Same;subst name;exact(proj1 Pinned).
 - exact(IH _ position(proj2 Pinned)Found).
Qed.
End AguaLRomNamesAt.
Print Assumptions AguaLRomNamesAt.at_position.
