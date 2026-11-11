(** Every retained field of the full nested telescope comes from its
    precise field derivation, in the same position as its recorded kind. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockInstall BlockPositivity NestedPosDeriv.
Import ListNotations.
Unset Implicit Arguments.
Module NestedTeleFields.
Import BlockInstallation BlockPositivity NestedPositivity.
Section Fields.
Variables(ops:CheckerOps)(env:Env)(ctx:NestCtx).
Definition Selected j:=match j with
  |tele prog base nf j cur kinds fields res=>forall i nd,nth_error fields i=Some nd->
    exists a kind ts,nth_error kinds i=Some kind/\PosD ops env ctx(field prog(base+j+i)0 a kind nd)ts
  |_=>True end.
Theorem selected:forall j ts,PosD ops env ctx j ts->Selected j.
Proof.
  intros j ts deriv;induction deriv;cbn[Selected];try exact I.
  - intros i nd impossible;destruct i;discriminate.
  - intros[|i]out found;cbn[nth_error]in found.
    + inversion found;subst out;exists a,kind,ts;split;[reflexivity|rewrite Nat.add_0_r;exact deriv1].
    + destruct(IHderiv2 i out found)as[input[tag[visits[kind_found step]]]].
      exists input,tag,visits;split;[exact kind_found|].
      replace(base+j+S i)with(base+S j+i)by lia;exact step.
Qed.
End Fields.
End NestedTeleFields.
Print Assumptions NestedTeleFields.selected.
