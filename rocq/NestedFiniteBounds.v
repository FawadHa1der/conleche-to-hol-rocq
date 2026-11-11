(** A retained field's support bound reads only the actual finite
    parameter positions and earlier ordinary fields. The unused outer
    base is discharged by the syntactic closed-reading bound. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  BlockInstall BlockPositivity OpenTyping HoleMono HoleAcc FlatPosMono TeleAcc FieldWalkFacts U4Slots FieldInvariants
  BoundInvariant NestedAccMotive NestedTelescopeBounds TelescopeMaskedBounds NestedFiniteScope.
Unset Implicit Arguments.
Module NestedFiniteBounds.
Import BlockInstallation BlockPositivity.
Section Bounds.
Context{V:Type}(C:P.Ops V)(M:P.Meta V).
Variable ctx:NestCtx.
Theorem uniform:forall prog fields kinds res af,
  NestedTelescopeBounds.Invariants C M ctx prog(hiAt ctx(length prog))fields af->
  ConstructorU4Slots.FieldsScoped(hiAt ctx(length prog))fields->
  fvarRange res<=hiAt ctx(length prog)+length fields->
  ConstructorFieldWalk.U4 kinds(length fields)(closeTelescope fields(hiAt ctx(length prog))res)->
  forall l rho rho',TelescopeMaskedBounds.Agree
    (TelescopeMaskedBounds.ParamPos(hiAt ctx(length prog))(ctxNumParams ctx))
    (ConstructorFieldInvariants.ordOf kinds)l rho rho'->af l rho=af l rho'.
Proof.
  intros prog fields kinds res af[invariant outside]scope res_scope unused l rho rho' agree.
  destruct(Nat.lt_ge_cases l(length fields))as[inside|out].
  - destruct(nth_error fields l)as[nf|]eqn:selected;[|apply nth_error_None in selected;lia].
    apply(invariant l nf selected(fun i=>ConstructorFieldInvariants.Ignored kinds l i\/hiAt ctx(length prog)+l<=i)).
    + apply PositivityBoundInvariant.noBVar_or.
      * exact(ConstructorFieldInvariants.u4_ignored fields(hiAt ctx(length prog))res kinds(length fields)l nf
          scope res_scope eq_refl unused selected).
      * apply NestedFiniteScope.reading;exact(ConstructorFieldInvariants.fieldsScoped_nth fields(hiAt ctx(length prog))l nf scope selected).
    + intros i scoped_parameter parameter;apply(proj2(agree i)).
      * unfold hiAt in *;lia.
      * unfold TelescopeMaskedBounds.ParamPos;unfold hiAt in *;split;lia.
    + apply NestedFiniteScope.agreement;[unfold hiAt;lia|exact agree].
  - rewrite!outside by exact out;reflexivity.
Qed.
End Bounds.
End NestedFiniteBounds.
Print Assumptions NestedFiniteBounds.uniform.
