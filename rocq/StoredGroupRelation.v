(** The actual reached group's comparable-tuple relation is an
    accessibility hole frame. New-hole arities are derived from stored
    syntax, their values are in actual group order, and positive point
    exclusion follows from the primitive-derived strict family space.
    Context satisfaction is a separate constructor-reading obligation. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  Family Tuple BlockPositivity NestedPosDeriv HoleMono HoleAcc FlatPosAcc
  StoredLfpDatum StoredFormerSyntax StoredContainerGroup StoredGroupValues StoredGroupCoordinates StoredGroupArity
  NestedHolePositions NestedAccessibilityRelation.
Import ListNotations.
Unset Implicit Arguments.
Module StoredGroupRelation.
Import BlockPositivity.
Section Relation.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(ctx:NestCtx)(cval:Name->(Name->nat)->V)(datum:StoredLfpDatum.Data V).
Hypothesis clause:StoredLfpDatum.Clause C M H datum cval.
Hypothesis syntax:StoredFormerSyntax.Holds env cval datum.
Hypothesis lookup:forall n,ctxFind ctx n=Env_find env n.
Variables(prog:list NestHole)(us:list Level)(ds:list Expr)(grp:list(Name*Expr))(psi:Name->nat)
  (parameters:(nat->V)->nat->V)(r:@HoleMonotonicity.FrameRel V).
Hypothesis names:length(StoredLfpDatum.names datum)=StoredLfpDatum.members datum.
Hypothesis group:StoredContainerGroup.Facts ctx datum(hiAt ctx(length prog))us ds grp.
Hypothesis params:length ds=length(StoredLfpDatum.params datum psi).
Local Definition news:=NestedPositivity.grpNews us ds(hiAt ctx(length prog))grp.
Definition Allowed rho rho' small large:=exists X Y,
  Tuples.InTupleSpace C M(StoredLfpDatum.level datum psi)(StoredLfpDatum.width datum)
    (StoredLfpDatum.indices C M H datum psi(parameters rho))X /\
  Tuples.InTupleSpace C M(StoredLfpDatum.level datum psi)(StoredLfpDatum.width datum)
    (StoredLfpDatum.indices C M H datum psi(parameters rho'))Y /\
  small=StoredGroupValues.values C M H datum psi grp(parameters rho)X /\
  large=StoredGroupValues.values C M H datum psi grp(parameters rho')Y.
Definition Rel:=NestedAccessibilityRelation.extend r Allowed.
Lemma lengths:forall rho rho' small large,Allowed rho rho' small large->
  length small=length news /\length large=length news.
Proof.
  intros rho rho' small large[X[Y[typed[typed'[-> ->]]]]];rewrite!StoredGroupValues.length_values.
  unfold news,NestedPositivity.grpNews;rewrite length_map;auto.
Qed.
Hypothesis agree:HoleMonotonicity.AgreesOff r
  (HoleMonotonicity.closedHoles(hiAt ctx(length prog))(ctxNumParams ctx)(hiAt ctx(length prog))).
Theorem frame:FlatPositivityAcc.AccHoleFrame ctx(rev news++prog)(hiAt ctx(length prog)+length grp)
  (NestedHolePositions.Q ctx(rev news++prog)(hiAt ctx(length prog)+length grp))Rel.
Proof.
  assert(len:length news=length grp)by(unfold news,NestedPositivity.grpNews;apply length_map).
  rewrite <-len;exact(NestedAccessibilityRelation.frame ctx prog news r Allowed lengths agree).
Qed.
Hypothesis inherited:HoleAccessibility.PtFreeOn C M H(NestedHolePositions.Q ctx prog(hiAt ctx(length prog)))r.
Theorem point_free:StoredLfpDatum.level datum psi<>0->
  HoleAccessibility.PtFreeOn C M H(NestedHolePositions.Q ctx(rev news++prog)(hiAt ctx(length prog)+length grp))Rel.
Proof.
  intro positive;assert(len:length news=length grp)by(unfold news,NestedPositivity.grpNews;apply length_map).
  rewrite <-len;apply(NestedAccessibilityRelation.point_free C M H ctx prog news r Allowed lengths inherited).
  intros rho rho' small large rel[X[Y[typed[typed'[-> ->]]]]]p key found xs arity.
  unfold news,NestedPositivity.grpNews in found;rewrite nth_error_map in found.
  destruct(nth_error grp p)as[row|]eqn:selected;[inversion found;subst key|discriminate].
  pose proof(StoredGroupValues.selected C M H datum psi grp(parameters rho)X p row selected)as value.
  pose proof(nth_error_nth _ _ (P.pt C M)value)as at_value;rewrite at_value.
  apply(StoredGroupValues.point_free C M H datum psi(parameters rho)X
    (StoredGroupCoordinates.index datum(fst row))positive).
  - destruct(StoredGroupCoordinates.selected V ctx datum _ _ _ _ names group p row selected)as[_[bound _]].
    pose proof(StoredLfpDatum.members_first C M H datum cval clause);lia.
  - exact typed.
  - change(length xs=nestArity ctx(fst row)-length ds)in arity.
    rewrite(StoredGroupArity.group C M H env ctx cval datum clause syntax lookup _ _ _ _ names group psi params row
      (nth_error_In grp p selected))in arity;exact arity.
Qed.
End Relation.
End StoredGroupRelation.
Print Assumptions StoredGroupRelation.frame.
Print Assumptions StoredGroupRelation.point_free.
