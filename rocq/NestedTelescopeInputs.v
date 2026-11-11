(** Recover the original telescope opening from the complete keyed
    positivity derivation. Normalized fields do not replace the source
    annotations used to open dependent continuations. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockInstall BlockPositivity NestedPosDeriv.
Import ListNotations.
Unset Implicit Arguments.
Module NestedTelescopeInputs.
Import BlockInstallation BlockPositivity NestedPositivity.
Definition Opened j:=match j with
  |tele prog base nf offset cur kinds fields res=>exists vars,
    openPisAtFvars nf cur(base+offset)=Some(vars,res) /\length vars=nf
  |_=>True end.
Theorem opened:forall ops env ctx j ts,PosD ops env ctx j ts->Opened j.
Proof.
  intros ops env ctx j ts deriv;induction deriv;cbn[Opened];try exact I.
  - exists[];split;reflexivity.
  - destruct IHderiv2 as[vars[run count]].
    exists(EFVar(base+j)a::vars);split;[|cbn;congruence].
    cbn[openPisAtFvars];replace(S(base+j))with(base+S j)by lia.
    rewrite run;reflexivity.
Qed.
End NestedTelescopeInputs.
Print Assumptions NestedTelescopeInputs.opened.
