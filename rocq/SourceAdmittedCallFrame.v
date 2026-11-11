(** Full source admission supplies the actual parameter and outer-frame
    coordinates needed by wStar, hence its off-hole agreement for every
    generated recursive field call. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics BlockPositivity
  HoleMono CtorReturn NestedPosDeriv StoredLfpDatum SourceNodeValuation SourceNodeAdmissible
  CallSubstitutionSyntax CallSubstitutionReading CallSubstitutionFrame.
Import ListNotations.
Unset Implicit Arguments.
Module SourceAdmittedCallFrame.
Import BlockPositivity NestedPositivity.
Section Frame.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(cval:Name->(Name->nat)->V)(env:Env)(ctx:NestCtx)(own:StoredLfpDatum.Data V)(blocks:list(StoredLfpDatum.Data V))
  (ns:list PosTree)(phi:Name->nat)(base:nat->V)(xs:list V)(root:list Expr).
Local Abbreviation Val:=(SourceNodeAdmissible.Val C M H cval env ctx own blocks ns phi base xs root).
Theorem coordinates:forall owner G prog sigma,ctxNumParams ctx<=length xs->Val owner G prog sigma->
  (forall v,v<ctxNumParams ctx->sigma(hiAt ctx(length prog)-1-v)=nth v xs(P.pt C M)) /\
  (forall q,sigma(q+hiAt ctx(length prog))=base q).
Proof.
  intros owner G prog sigma count accepted.
  pose proof(SourceNodeAdmissible.agree C M H cval env ctx own blocks ns phi base xs root owner G prog sigma accepted)as agree.
  split.
  - intros v low;rewrite agree by(unfold HoleMonotonicity.closedHoles,hiAt;lia).
    rewrite(SourceNodeValuation.trueVal_image C M H cval env phi ctx base xs prog v count ltac:(unfold hiAt;lia)).
    exact(SourceNodeValuation.parameter_value C M H cval env phi ctx base xs prog v count low).
  - intro q;rewrite agree by(unfold HoleMonotonicity.closedHoles;lia).
    unfold SourceNodeValuation.trueVal;rewrite ConstructorReturnReading.consList_high
      by(rewrite SourceNodeValuation.values_length by exact count;lia).
    rewrite SourceNodeValuation.values_length by exact count;replace(q+hiAt ctx(length prog)-hiAt ctx(length prog))with q by lia;reflexivity.
Qed.
Theorem checked:forall owner G prog sigma,Val owner G prog sigma->forall i rp fvs fs,
  length xs=rp->ctxNumParams ctx<=rp->length fs=length fvs->i<=length fvs->
  (forall j,j<length fvs->exists ty,nth_error fvs j=Some(EFVar(rp+j)ty))->
  HoleMonotonicity.AgreeOff(HoleMonotonicity.closedHoles(hiAt ctx(length prog)+i)(ctxNumParams ctx)(hiAt ctx(length prog)))
    (CallSubstitutionReading.frame cval env phi(hiAt ctx(length prog)+i)(rp+length fvs)(CallSubstitutionSyntax.callSubst ctx prog fvs)
      (HoleMonotonicity.consList(xs++fs)base))(HoleMonotonicity.consList(firstn i fs)sigma).
Proof.
  intros owner G prog sigma accepted i rp fvs fs prefix params count before vars.
  destruct(coordinates owner G prog sigma ltac:(lia)accepted)as[parameters tail].
  exact(CallSubstitutionFrame.actual C M H cval env phi ctx prog i rp fvs xs fs prefix params count before vars base sigma parameters tail).
Qed.
End Frame.
End SourceAdmittedCallFrame.
Print Assumptions SourceAdmittedCallFrame.checked.
