(** Every actual stack-hole coordinate reads the named former at its
    owner's ancestor valuation. The coordinate and suffix are computed
    from the reverse stack; no semantic hole equation is assumed. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics BlockPositivity OpenTyping
  SourceFrame SourceSpines GeneratedPrefixClosed SourceNodeReadback SourceNodeValuation SourceNodeValuationStep
  SourceNodeValuationExtension SourceNodeHolePosition.
Import ListNotations.
Unset Implicit Arguments.
Module SourceNodeHoleReading.
Import BlockPositivity OpenTyping.
Section Reading.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(cval:Name->(Name->nat)->V)(env:Env)(phi:Name->nat)(ctx:NestCtx)(base:nat->V)(xs:list V).
Local Abbreviation trueVal:=(SourceNodeValuation.trueVal C M H cval env phi ctx base xs).
Theorem application:forall prog anc i h,
  ctxNumParams ctx<=length xs->Forall GeneratedPrefixClosed.Closed(ctxParams ctx)->
  SourceNodeReadback.ClosedStack prog->nth_error(rev prog)i=Some h->
  length anc<=i->(exists prefix,prog=prefix++anc)->
  Forall(SourceFrame.Frame(hiAt ctx(length anc)))(keyArgs(holeKey h))->
  trueVal prog(hiAt ctx(length prog)-1-hiAt ctx i)=
    interp cval env phi(trueVal anc)(readAt(hiAt ctx(length anc))
      (mkAppN(EConst(keyName(holeKey h))(keyLevels(holeKey h)))(keyArgs(holeKey h)))).
Proof.
  intros prog anc i h count params closed found before suffix frames.
  destruct(SourceNodeHolePosition.owner_suffix NestHole prog anc i h found before suffix)
    as[extra[middle[equal size]]].
  assert(high:hiAt ctx i<hiAt ctx(length prog))by(rewrite equal,length_app;cbn[length];unfold hiAt;lia).
  rewrite(SourceNodeValuation.trueVal_image C M H cval env phi ctx base xs prog(hiAt ctx i)count high).
  rewrite equal;unfold SourceNodeValuation.imageValue.
  rewrite(SourceNodeReadback.image_suffix ctx extra(h::(middle++anc))(hiAt ctx i))by(cbn[length];unfold hiAt;lia).
  fold(SourceNodeValuation.imageValue C M H cval env phi ctx base xs(h::(middle++anc))(hiAt ctx i)).
  rewrite <-size.
  rewrite(SourceNodeValuationStep.application C M H cval env phi ctx base xs h(middle++anc)count params).
  - apply SourceNodeValuationExtension.reading;apply SourceSpines.frame;split;[|exact frames].
    unfold SourceFrame.Frame,SourceFrame.WScoped,SourceFrame.LeavesBounded;cbn;tauto.
  - rewrite equal in closed;apply Forall_app in closed as[_ closed];inversion closed;assumption.
  - apply Forall_forall;intros e inside;destruct(proj1(Forall_forall _ _)frames e inside)as[scope rest].
    split;[apply(SourceFrame.wscoped_mono e(hiAt ctx(length anc)));[rewrite length_app;unfold hiAt;lia|exact scope]|exact rest].
Qed.
End Reading.
End SourceNodeHoleReading.
Print Assumptions SourceNodeHoleReading.application.
