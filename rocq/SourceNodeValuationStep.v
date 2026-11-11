(** Extending an actual positivity stack pushes the interpreted named
    former application. The read-back valuation is computed from syntax;
    this equation supplies its semantic context extension. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  BlockPositivity OpenTyping HoleMono CtorReturn GeneratedPrefixClosed CrestReturnFacts
  SourceNodeReadback SourceNodeValuation SourceSpines SourceFrame FlatFieldTelescope.
Import ListNotations.
Unset Implicit Arguments.
Module SourceNodeValuationStep.
Import BlockPositivity OpenTyping.
Section Step.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(cval:Name->(Name->nat)->V)(env:Env)(phi:Name->nat)(ctx:NestCtx)(base:nat->V)(xs:list V).
Local Abbreviation imageValue:=(SourceNodeValuation.imageValue C M H cval env phi ctx base xs).
Local Abbreviation values:=(SourceNodeValuation.values C M H cval env phi ctx base xs).
Local Abbreviation trueVal:=(SourceNodeValuation.trueVal C M H cval env phi ctx base xs).
Lemma values_step:forall h occ,
  values(h::occ)=values occ++[imageValue(h::occ)(hiAt ctx(length occ))].
Proof.
  intros h occ;unfold SourceNodeValuation.values,SourceNodeValuation.holeValues.
  replace(hiAt ctx(length(h::occ))-ctxNumParams ctx)with(S(hiAt ctx(length occ)-ctxNumParams ctx))by(unfold hiAt;cbn;lia).
  rewrite seq_S,map_app;cbn[map].
  replace(ctxNumParams ctx+(0+(hiAt ctx(length occ)-ctxNumParams ctx)))with(hiAt ctx(length occ))by(unfold hiAt;lia).
  rewrite <-app_assoc;f_equal;f_equal;apply map_ext_in;intros i inside.
  apply in_seq in inside;unfold SourceNodeValuation.imageValue.
  pose proof(SourceNodeReadback.image_suffix ctx[h]occ(ctxNumParams ctx+i)ltac:(unfold hiAt in *;lia))as same.
  cbn[List.app]in same;rewrite same;reflexivity.
Qed.
Lemma trueVal_step:forall h occ,
  trueVal(h::occ)=push(imageValue(h::occ)(hiAt ctx(length occ)))(trueVal occ).
Proof.
  intros h occ;unfold SourceNodeValuation.trueVal;rewrite values_step,<-FlatFieldTelescope.consList_append;reflexivity.
Qed.
Theorem application:forall h occ,ctxNumParams ctx<=length xs->
  Forall GeneratedPrefixClosed.Closed(ctxParams ctx)->SourceNodeReadback.ClosedStack occ->
  Forall(SourceFrame.Frame(hiAt ctx(length occ)))(keyArgs(holeKey h))->
  imageValue(h::occ)(hiAt ctx(length occ))=
    interp cval env phi(trueVal occ)(readAt(hiAt ctx(length occ))
      (mkAppN(EConst(keyName(holeKey h))(keyLevels(holeKey h)))(keyArgs(holeKey h)))).
Proof.
  intros h occ count parameters stack frames.
  unfold SourceNodeValuation.imageValue,SourceNodeReadback.image.
  assert(low:(hiAt ctx(length occ)<?ctxNumParams ctx)=false)by(apply Nat.ltb_ge;unfold hiAt;lia).
  rewrite low;cbn[nestHoleImg];rewrite Nat.eqb_refl.
  pose proof(CrestReturnFacts.replaceFVars_apps(keyArgs(holeKey h))(EConst(keyName(holeKey h))(keyLevels(holeKey h)))(nestHoleImg ctx occ))as apps.
  cbn[replaceFVars]in apps;rewrite <-apps.
  assert(frame:SourceFrame.Frame(hiAt ctx(length occ))
    (mkAppN(EConst(keyName(holeKey h))(keyLevels(holeKey h)))(keyArgs(holeKey h)))).
  { apply SourceSpines.frame;split;[unfold SourceFrame.Frame,SourceFrame.WScoped,SourceFrame.LeavesBounded;cbn;tauto|exact frames]. }
  apply(SourceNodeValuation.readback_value C M H cval env phi ctx base xs occ _ count parameters stack).
  - apply SourceFrame.wscoped_range;exact(proj1 frame).
  - exact(proj1(proj2 frame)).
Qed.
Theorem push_application:forall h occ,ctxNumParams ctx<=length xs->
  Forall GeneratedPrefixClosed.Closed(ctxParams ctx)->SourceNodeReadback.ClosedStack occ->
  Forall(SourceFrame.Frame(hiAt ctx(length occ)))(keyArgs(holeKey h))->
  trueVal(h::occ)=push(interp cval env phi(trueVal occ)(readAt(hiAt ctx(length occ))
    (mkAppN(EConst(keyName(holeKey h))(keyLevels(holeKey h)))(keyArgs(holeKey h)))))(trueVal occ).
Proof. intros;rewrite trueVal_step,application by assumption;reflexivity. Qed.
End Step.
End SourceNodeValuationStep.
Print Assumptions SourceNodeValuationStep.push_application.
