(** Joint accessibility of a recorded least fixed point on a reached group.
    Constructor supports are the induction input; all operator accessibility,
    closure and mixed-fixed-point laws are derived from the stored Clause.
    ObjChoice is the explicit source metatheory for choosing support maps;
    at source holes it is instantiated by the existing OccChoice parameter. *)
From ConLeche Require Import Primitive SetTheory CoreBridge Family Tuple Access
  AccessGroups AccessParamGroup Syntax StoredLfpDatum StoredLfpAccess.
Unset Implicit Arguments.
Module StoredJointAccess.
Section Group.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Variables(datum:StoredLfpDatum.Data V)(acval:Name->(Name->nat)->V).
Hypothesis clause:StoredLfpDatum.Clause C M H datum acval.
Context(TupleExt:forall f g:nat->V,(forall n,f n=g n)->f=g)(TreeMeta:P.Meta(Accessibility.BT V)).
Context{Param Obj:Type}(obj0:Obj)(ObjChoice:P.Meta(V->Obj)).
Variables(psi:Name->nat)(parameters:Param->nat->V)(valid:Param->Prop)(related:Param->Param->Prop)
  (held:Param->Obj->Prop)(group:nat->Prop)(bound:Param->V).
Hypothesis satisfied:forall p,valid p->StoredLfpDatum.ParameterSat C M H datum psi(parameters p).
Local Abbreviation level:=(StoredLfpDatum.level datum psi).
Local Abbreviation width:=(StoredLfpDatum.width datum).
Local Abbreviation indices:=(fun p=>StoredLfpDatum.indices C M H datum psi(parameters p)).
Local Abbreviation carrier:=(fun p=>StoredLfpDatum.carrier C M H datum psi(parameters p)).
Definition mixed p Y:=GroupAccessibility.mixT M group(carrier p)Y.
Definition operator p Y:=StoredLfpDatum.operator datum psi(parameters p)(mixed p Y).
Definition FitJoint:=forall p Y,valid p->Tuples.InTupleSpace C M level width(indices p)Y->
  forall c,c<width->group c->forall t,P.mem C t(indices p c)->forall j fs,
  StoredLfpDatum.Fits C M H datum psi(parameters p)(mixed p Y)t c j fs->
  exists B(g:V->Obj+(nat*(V*V))),Families.Subset C B(bound p) /\
    (forall b,P.mem C b B->ParameterGroupAccessibility.ItemIn C M width group held(indices p)p Y(g b)) /\
    forall p' Y',related p p'->valid p'->Tuples.InTupleSpace C M level width(indices p')Y'->
      (forall b,P.mem C b B->ParameterGroupAccessibility.ItemIn C M width group held(indices p')p' Y'(g b))->
      StoredLfpDatum.Fits C M H datum psi(parameters p')(mixed p' Y')t c j fs.
Theorem mixed_typed:forall p Y,Tuples.InTupleSpace C M level width(indices p)Y->
  Tuples.InTupleSpace C M level width(indices p)(mixed p Y).
Proof.
  intros p Y typed;apply GroupAccessibility.mixT_mem;[apply(Tuples.lfpTuple_mem C M H)|exact typed].
Qed.
Hypothesis domains:forall p p',related p p'->forall c,group c->indices p c=indices p' c.
Theorem joint:FitJoint->ParameterGroupAccessibility.AccJointG C M level width indices valid related held group operator bound.
Proof.
  intros fits p Y hp typed c hc selected t ht x hx.
  destruct(proj1(StoredLfpDatum.fibre C M H datum acval clause psi(parameters p)(satisfied p hp)
    (mixed p Y)(mixed_typed p Y typed)c hc t ht x)hx)as[j[fs[fit equal]]].
  destruct(fits p Y hp typed c hc selected t ht j fs fit)as[B[g[small[items keep]]]].
  exists B,g;split;[exact small|split;[exact items|]].
  intros p' Y' relation hp' typed' items'.
  assert(ht':P.mem C t(indices p' c))by(rewrite <-(domains p p' relation c selected);exact ht).
  apply(proj2(StoredLfpDatum.fibre C M H datum acval clause psi(parameters p')(satisfied p' hp')
    (mixed p' Y')(mixed_typed p' Y' typed')c hc t ht' x)).
  exists j,fs;split;[exact(keep p' Y' relation hp' typed' items')|exact equal].
Qed.
Theorem mixed_closed:forall p,valid p->exists L,Tuples.IsClosedTuple C M level width(indices p)(operator p)L.
Proof.
  intros p hp;exists(carrier p);apply(GroupAccessibility.mixT_isClosed C M H TupleExt).
  - exact(StoredLfpAccess.closed C M H datum acval clause TupleExt TreeMeta psi(parameters p)(satisfied p hp)).
  - exact(StoredLfpAccess.monotone C M H datum acval clause psi(parameters p)(satisfied p hp)).
  - exact(StoredLfpDatum.maps C M H datum acval clause psi(parameters p)(satisfied p hp)).
Qed.
Theorem mixed_maps:forall p,valid p->Tuples.MapsTuple C M level width(indices p)(operator p).
Proof.
  intros p hp;apply(GroupAccessibility.mixT_mapsTuple C M).
  - exact(StoredLfpDatum.maps C M H datum acval clause psi(parameters p)(satisfied p hp)).
  - apply(Tuples.lfpTuple_mem C M H).
Qed.
Theorem mixed_accessible:forall p,valid p->exists a,Accessibility.AccTuple C M level width(indices p)width(indices p)(operator p)a.
Proof.
  intros p hp;destruct(StoredLfpAccess.accessible C M H datum acval clause psi(parameters p)(satisfied p hp))as[a[small acc]].
  exists a;apply(GroupAccessibility.accTuple_mixT C M H);[exact acc|apply(Tuples.lfpTuple_mem C M H)].
Qed.
Theorem mixed_carrier:forall p,valid p->forall c,c<width->group c->
  Tuples.lfpTuple C M level width(indices p)(operator p)c=carrier p c.
Proof.
  intros p hp c hc selected;apply(GroupAccessibility.lfpTuple_mixT C M H TupleExt).
  - exact(StoredLfpAccess.closed C M H datum acval clause TupleExt TreeMeta psi(parameters p)(satisfied p hp)).
  - exact(StoredLfpAccess.monotone C M H datum acval clause psi(parameters p)(satisfied p hp)).
  - exact(StoredLfpDatum.maps C M H datum acval clause psi(parameters p)(satisfied p hp)).
  - exact hc.
  - exact selected.
Qed.
Theorem accessible:FitJoint->forall p,valid p->forall c,c<width->group c->forall t,
  P.mem C t(indices p c)->forall x,P.mem C x(P.app C M(carrier p c)t)->
  exists B(g:V->Obj),Families.Subset C B(Accessibility.accPaths C M(bound p)) /\
    (forall b,P.mem C b B->held p(g b)) /\
    forall p',related p p'->valid p'->(forall b,P.mem C b B->held p'(g b))->
      P.mem C x(P.app C M(carrier p' c)t).
Proof.
  intros fits p hp c hc selected t ht x hx.
  change(P.mem C x(P.app C M(StoredLfpDatum.carrier C M H datum psi(parameters p)c)t))in hx.
  rewrite <-(mixed_carrier p hp c hc selected)in hx.
  destruct(ParameterGroupAccessibility.lfpP_acc_group C M H obj0 ObjChoice level width indices valid related held group operator bound
    domains mixed_closed mixed_maps mixed_accessible(joint fits)p hp c hc selected t ht x hx)as[B[g[small[items keep]]]].
  exists B,g;split;[exact small|split;[exact items|]].
  intros p' relation hp' held';change(P.mem C x(P.app C M(StoredLfpDatum.carrier C M H datum psi(parameters p')c)t)).
  rewrite <-(mixed_carrier p' hp' c hc selected).
  exact(keep p' relation hp' held').
Qed.
Theorem bound_small:forall p,(level<>0->P.mem C(bound p)(P.tg C M level))->
  level<>0->P.mem C(Accessibility.accPaths C M(bound p))(P.tg C M level).
Proof. intros p small positive;apply(Accessibility.accPaths_mem C M H);[exact positive|apply small;exact positive]. Qed.
End Group.
End StoredJointAccess.
Print Assumptions StoredJointAccess.accessible.
