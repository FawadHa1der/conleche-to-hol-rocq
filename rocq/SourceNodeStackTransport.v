(** Coordinate, true-frame and admitted-hole transport below newly
    pushed source stack entries. These are computed from the actual
    read-back valuation, including repeated identical holes. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics BlockPositivity
  OpenTyping HoleMono SpineModel CtorReturn NestedPosDeriv StoredLfpDatum SourceFrame SourceNodeAdmissible
  NestedSubstitutionReading SourceNodeValuation SourceNodeValuationExtension.
Import ListNotations.
Unset Implicit Arguments.
Module SourceNodeStackTransport.
Import BlockPositivity NestedPositivity OpenTyping.
Lemma coordinate:forall ctx(extra prog:list NestHole)v,v<hiAt ctx(length prog)->
  hiAt ctx(length(extra++prog))-1-v=hiAt ctx(length prog)-1-v+length extra.
Proof. intros;rewrite length_app;unfold hiAt in *;lia. Qed.
Section Transport.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(cval:Name->(Name->nat)->V)(env:Env)(ctx:NestCtx)(phi:Name->nat)(base:nat->V)(xs:list V).
Local Abbreviation trueVal:=(SourceNodeValuation.trueVal C M H cval env phi ctx base xs).
Lemma true_tail:forall extra prog q,trueVal(extra++prog)(q+length extra)=trueVal prog q.
Proof.
  intros extra prog q;destruct(SourceNodeValuationExtension.values C M H cval env phi ctx base xs extra prog)as[vs[size equal]].
  rewrite equal,<-size,ConstructorReturnReading.consList_high by lia.
  replace(q+length vs-length vs)with q by lia;reflexivity.
Qed.
Theorem agree:forall extra prog vs sigma,length vs=length extra->
  HoleMonotonicity.AgreeOff(HoleMonotonicity.closedHoles(hiAt ctx(length prog))(ctxNumParams ctx)(hiAt ctx(length prog)))sigma(trueVal prog)->
  HoleMonotonicity.AgreeOff(HoleMonotonicity.closedHoles(hiAt ctx(length(extra++prog)))(ctxNumParams ctx)(hiAt ctx(length(extra++prog))))
    (HoleMonotonicity.consList vs sigma)(trueVal(extra++prog)).
Proof.
  intros extra prog vs sigma size old p outside.
  assert(lower:length extra<=p).
  { destruct(Nat.le_gt_cases(length extra)p);[assumption|exfalso;apply outside;unfold HoleMonotonicity.closedHoles,hiAt;rewrite length_app;lia]. }
  replace p with(p-length extra+length extra)by lia;rewrite true_tail.
  rewrite ConstructorReturnReading.consList_high by lia.
  replace(p-length extra+length extra-length vs)with(p-length extra)by lia.
  apply old;intro hole;apply outside;unfold HoleMonotonicity.closedHoles,hiAt in *;rewrite length_app;lia.
Qed.
Theorem key_frame:forall extra prog args,Forall(SourceFrame.Frame(hiAt ctx(length prog)))args->
  SourceNodeAdmissible.keyFrame C M H cval env ctx phi base(extra++prog)(trueVal(extra++prog))args=
  SourceNodeAdmissible.keyFrame C M H cval env ctx phi base prog(trueVal prog)args.
Proof.
  intros extra prog args frames;unfold SourceNodeAdmissible.keyFrame,NestedSubstitutionReading.readValues;f_equal.
  apply map_ext_in;intros e inside;exact(SourceNodeValuationExtension.reading C M H cval env phi ctx base xs extra prog e
    (proj1(Forall_forall _ _)frames e inside)).
Qed.
Variables(own:StoredLfpDatum.Data V)(blocks:list(StoredLfpDatum.Data V))(ns:list PosTree).
Theorem fitted:forall extra prog vs sigma G G' v b m is,
  length vs=length extra->v<hiAt ctx(length prog)->
  (forall b m t y,G b m t y->G' b m t y)->
  SourceNodeAdmissible.FittedOrBelow C M H cval env ctx own blocks ns phi base xs G prog sigma(hiAt ctx(length prog)-1-v)b m is->
  SourceNodeAdmissible.FittedOrBelow C M H cval env ctx own blocks ns phi base xs G'(extra++prog)(HoleMonotonicity.consList vs sigma)
    (hiAt ctx(length(extra++prog))-1-v)b m is.
Proof.
  intros extra prog vs sigma G G' v b m is size lower grow old y inside.
  rewrite(coordinate ctx extra prog v lower),ConstructorReturnReading.consList_high in inside by lia.
  replace(hiAt ctx(length prog)-1-v+length extra-length vs)with(hiAt ctx(length prog)-1-v)in inside by lia.
  destruct(old y inside)as[good off];split;[intro fit;apply grow;exact(good fit)|intro outside].
  rewrite(coordinate ctx extra prog v lower),true_tail;exact(off outside).
Qed.
End Transport.
End SourceNodeStackTransport.
Print Assumptions SourceNodeStackTransport.fitted.
