(** The full carrier candidate is the computed source read-back valuation.
    Root coordinates and whole nested-group pushes are compared directly;
    no equality of forests or arbitrary candidate frames is assumed. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics BlockPositivity OpenTyping
  HoleMono CtorReturn FlatFieldTelescope NestedPosDeriv StoredLfpDatum StoredIndexedFrame StoredGroupValues StoredGroupCoordinates
  GeneratedPrefixClosed SourceFrame SourceSpines HoleBindingSyntax SourceNodeReadback SourceNodeValuation
  SourceNodeValuationStep SourceNodeValuationExtension SourceRootValuation.
Import ListNotations.
Unset Implicit Arguments.
Module SourceCarrierValuation.
Import BlockPositivity NestedPositivity OpenTyping.
Section Values.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(cval:Name->(Name->nat)->V)(env:Env)(phi:Name->nat)(ctx:NestCtx)(base:nat->V)(xs:list V).
Local Abbreviation trueVal:=(SourceNodeValuation.trueVal C M H cval env phi ctx base xs).
Theorem root:forall datum,
  StoredLfpDatum.members datum=length(ctxNames ctx)->
  (forall m,m<length(ctxNames ctx)->trueVal[](hiAt ctx 0-1-(ctxNumParams ctx+m))=
    StoredLfpDatum.holeValue C M H datum phi(SourceRootValuation.parameters ctx base xs)
      (StoredLfpDatum.carrier C M H datum phi(SourceRootValuation.parameters ctx base xs))m)->
  forall i,StoredLfpDatum.frame C M H datum phi(SourceRootValuation.parameters ctx base xs)
    (StoredLfpDatum.carrier C M H datum phi(SourceRootValuation.parameters ctx base xs))i=trueVal[]i.
Proof.
  intros datum members holes i;unfold StoredLfpDatum.frame;rewrite StoredIndexedFrame.sequence,members.
  destruct(i<?length(ctxNames ctx))eqn:before.
  - apply Nat.ltb_lt in before;rewrite <-(holes(length(ctxNames ctx)-1-i)ltac:(lia)).
    replace(hiAt ctx 0-1-(ctxNumParams ctx+(length(ctxNames ctx)-1-i)))with i by(unfold hiAt;lia);reflexivity.
  - apply Nat.ltb_ge in before;unfold SourceNodeValuation.trueVal,SourceNodeValuation.values.
    rewrite <-FlatFieldTelescope.consList_append,ConstructorReturnReading.consList_high.
    + unfold SourceNodeValuation.holeValues;rewrite length_map,length_seq.
      replace(hiAt ctx(length[])-ctxNumParams ctx)with(length(ctxNames ctx))by(unfold hiAt;cbn;lia);reflexivity.
    + unfold SourceNodeValuation.holeValues;rewrite length_map,length_seq;unfold hiAt;cbn;lia.
Qed.
Definition application occ h:=interp cval env phi(trueVal occ)(readAt(hiAt ctx(length occ))
  (mkAppN(EConst(keyName(holeKey h))(keyLevels(holeKey h)))(keyArgs(holeKey h)))).
Theorem pushes:forall extra occ,
  ctxNumParams ctx<=length xs->Forall GeneratedPrefixClosed.Closed(ctxParams ctx)->SourceNodeReadback.ClosedStack occ->
  (forall h,In h extra->Forall(SourceFrame.Frame(hiAt ctx(length occ)))(keyArgs(holeKey h)))->
  trueVal(extra++occ)=HoleMonotonicity.consList(map(application occ)(rev extra))(trueVal occ).
Proof.
  induction extra as[|h extra ih];intros occ count parameters closed frames;[reflexivity|].
  assert(hframes:Forall(SourceFrame.Frame(hiAt ctx(length occ)))(keyArgs(holeKey h)))by(apply frames;left;reflexivity).
  assert(other:forall h',In h' extra->Forall(SourceFrame.Frame(hiAt ctx(length occ)))(keyArgs(holeKey h')))
    by(intros h' inside;apply frames;right;exact inside).
  assert(stack:SourceNodeReadback.ClosedStack(extra++occ)).
  { apply Forall_app;split;[|exact closed];apply Forall_forall;intros h' inside.
    apply Forall_forall;intros a member;exact(proj1(proj2(proj1(Forall_forall _ _)(other h' inside)a member))). }
  cbn[List.app rev];rewrite SourceNodeValuationStep.push_application;try assumption.
  2:{ apply Forall_forall;intros a inside;apply(HoleBindingSyntax.frame_mono(hiAt ctx(length occ))).
      - rewrite length_app;unfold hiAt;lia.
      - exact(proj1(Forall_forall _ _)hframes a inside). }
  rewrite(SourceNodeValuationExtension.reading C M H cval env phi ctx base xs extra occ).
  2:{ apply SourceSpines.frame;split;[unfold SourceFrame.Frame,SourceFrame.WScoped,SourceFrame.LeavesBounded;cbn;tauto|exact hframes]. }
  rewrite(ih occ count parameters closed other),map_app,<-FlatFieldTelescope.consList_append;reflexivity.
Qed.
Theorem group:forall datum psi occ us ds grp params,
  ctxNumParams ctx<=length xs->Forall GeneratedPrefixClosed.Closed(ctxParams ctx)->SourceNodeReadback.ClosedStack occ->
  Forall(SourceFrame.Frame(hiAt ctx(length occ)))ds->
  (forall p,In p grp->
    interp cval env phi(trueVal occ)(readAt(hiAt ctx(length occ))(mkAppN(EConst(fst p)us)ds))=
    StoredLfpDatum.holeValue C M H datum psi params(StoredLfpDatum.carrier C M H datum psi params)
      (StoredGroupCoordinates.index datum(fst p)))->
  trueVal(rev(grpNews us ds(hiAt ctx(length occ))grp)++occ)=
    HoleMonotonicity.consList(StoredGroupValues.values C M H datum psi grp params
      (StoredLfpDatum.carrier C M H datum psi params))(trueVal occ).
Proof.
  intros datum psi occ us ds grp params count parameters closed frames readings.
  rewrite pushes;try assumption.
  2:{ intros h inside;apply in_rev in inside;unfold grpNews in inside;apply in_map_iff in inside as[p[<- inside]];exact frames. }
  rewrite rev_involutive;unfold grpNews,StoredGroupValues.values,StoredGroupCoordinates.coordinates;rewrite !map_map.
  f_equal;apply map_ext_in;intros p inside;exact(readings p inside).
Qed.
End Values.
End SourceCarrierValuation.
Print Assumptions SourceCarrierValuation.group.
