(** Every owner-group key reads the owner's actual parameter frame from
    the whole current stack. Lower frames and unrelated later holes are
    eliminated by the concrete read-back valuation equations. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics BlockPositivity OpenTyping
  HoleMono SourceFrame NestedSubstitutionReading NestedPosDeriv SourcePosTree SourceNodeRuns SourceNodeOwners
  SourceNodeList SourceNodeFrameTie SourceNodeAncestorFrame SourceNodeValuation SourceNodeValuationExtension.
Import ListNotations.
Unset Implicit Arguments.
Module SourceNodeOwnerFrame.
Import BlockPositivity NestedPositivity OpenTyping.
Section Frame.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Context(TupleExt:forall f g:nat->V,(forall n,f n=g n)->f=g).
Variables(cval:Name->(Name->nat)->V)(env:Env)(ctx:NestCtx)(phi:Name->nat)(base:nat->V)(xs:list V).
Local Abbreviation trueVal:=(SourceNodeValuation.trueVal C M H cval env phi ctx base xs).
Theorem reading:forall ops t prog h,
  SourceNodeRuns.Runs ops env ctx t->ctxNumParams ctx<=length xs->
  (exists prefix,prog=prefix++SourcePosTree.ancestor t)->In h(SourceNodeOwners.group ctx t)->
  Forall(SourceFrame.Frame(hiAt ctx(length(SourcePosTree.ancestor t))))(keyArgs(SourcePosTree.key t))->
  HoleMonotonicity.consList(NestedSubstitutionReading.readValues cval env phi(hiAt ctx(length prog))(trueVal prog)(keyArgs(holeKey h)))
    (fun j=>trueVal prog(j+hiAt ctx(length prog)))=
    SourceNodeList.nodeFrame C M H cval env ctx phi base xs t.
Proof.
  intros ops t prog h run count[prefix suffix]member frames.
  unfold SourceNodeOwners.group,grpNews in member;apply in_map_iff in member as[p[<- member]];cbn[holeKey keyArgs].
  rewrite(SourceNodeFrameTie.lower_frame C M H TupleExt cval env ctx phi base xs prog count).
  rewrite(SourceNodeAncestorFrame.reading C M H TupleExt cval env ctx phi base xs t count(proj1(proj2(proj2 run)))frames).
  f_equal;unfold NestedSubstitutionReading.readValues;apply map_ext_in;intros e inside;rewrite suffix.
  apply SourceNodeValuationExtension.reading;exact(proj1(Forall_forall _ _)frames e inside).
Qed.
End Frame.
End SourceNodeOwnerFrame.
Print Assumptions SourceNodeOwnerFrame.reading.
