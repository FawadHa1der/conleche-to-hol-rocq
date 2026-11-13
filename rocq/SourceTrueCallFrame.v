(** The computed source valuation supplies call-substitution coordinates
    directly, without an arbitrary semantic admission witness. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics BlockPositivity
  HoleMono CtorReturn SourceNodeValuation CallSubstitutionSyntax CallSubstitutionReading CallSubstitutionFrame.
Import ListNotations.
Unset Implicit Arguments.
Module SourceTrueCallFrame.
Import BlockPositivity.
Section Frame.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(cval:Name->(Name->nat)->V)(env:Env)(ctx:NestCtx)(phi:Name->nat)(base:nat->V)(xs:list V).
Local Abbreviation sigma prog:=(SourceNodeValuation.trueVal C M H cval env phi ctx base xs prog).
Theorem coordinates:forall prog,ctxNumParams ctx<=length xs->
  (forall v,v<ctxNumParams ctx->sigma prog(hiAt ctx(length prog)-1-v)=nth v xs(P.pt C M)) /\
  (forall q,sigma prog(q+hiAt ctx(length prog))=base q).
Proof.
  intros prog count;split.
  - intros v low;rewrite(SourceNodeValuation.trueVal_image C M H cval env phi ctx base xs prog v count ltac:(unfold hiAt;lia)).
    exact(SourceNodeValuation.parameter_value C M H cval env phi ctx base xs prog v count low).
  - intro q;unfold SourceNodeValuation.trueVal;rewrite ConstructorReturnReading.consList_high
      by(rewrite SourceNodeValuation.values_length by exact count;lia).
    rewrite SourceNodeValuation.values_length by exact count;replace(q+hiAt ctx(length prog)-hiAt ctx(length prog))with q by lia;reflexivity.
Qed.
Theorem checked:forall prog i rp fvs fs,
  length xs=rp->ctxNumParams ctx<=rp->length fs=length fvs->i<=length fvs->
  (forall j,j<length fvs->exists ty,nth_error fvs j=Some(EFVar(rp+j)ty))->
  HoleMonotonicity.AgreeOff(HoleMonotonicity.closedHoles(hiAt ctx(length prog)+i)(ctxNumParams ctx)(hiAt ctx(length prog)))
    (CallSubstitutionReading.frame cval env phi(hiAt ctx(length prog)+i)(rp+length fvs)(CallSubstitutionSyntax.callSubst ctx prog fvs)
      (HoleMonotonicity.consList(xs++fs)base))(HoleMonotonicity.consList(firstn i fs)(sigma prog)).
Proof.
  intros prog i rp fvs fs prefix params count before vars.
  destruct(coordinates prog ltac:(lia))as[parameters tail].
  exact(CallSubstitutionFrame.actual C M H cval env phi ctx prog i rp fvs xs fs prefix params count before vars base(sigma prog)parameters tail).
Qed.
End Frame.
End SourceTrueCallFrame.
Print Assumptions SourceTrueCallFrame.checked.
