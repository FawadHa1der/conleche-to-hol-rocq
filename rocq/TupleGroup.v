(** SetModel/HoleClose.lean: least-fixed-point comparison restricted to a
    reached group. The complement retains its own least fixed point; no
    operator dependency assumption outside the group is introduced. *)
From ConLeche Require Import Primitive SetTheory CoreBridge Family Tuple.
Unset Implicit Arguments.
Module TupleGroup.
Section Group.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Definition mix(G:nat->Prop)(left right:nat->V):nat->V:=fun m=>if P.decide M(G m)then left m else right m.
Lemma mix_mem:forall w k indices G left right,
  Tuples.InTupleSpace C M w k indices left->Tuples.InTupleSpace C M w k indices right->
  Tuples.InTupleSpace C M w k indices(mix G left right).
Proof. intros w k indices G left right hl hr m hm;unfold mix;destruct(P.decide M(G m));[exact(hl m hm)|exact(hr m hm)]. Qed.
Theorem le_on:forall w k indices operator,
  (exists L,Tuples.IsClosedTuple C M w k indices operator L)->
  Tuples.MonoTuple C M w k indices operator->Tuples.MapsTuple C M w k indices operator->
  forall G B,Tuples.InTupleSpace C M w k indices B->
  (forall m,m<k->G m->Families.FamLe C M(indices m)
    (operator(mix G B(Tuples.lfpTuple C M w k indices operator))m)(B m))->
  forall m,m<k->G m->Families.FamLe C M(indices m)(Tuples.lfpTuple C M w k indices operator m)(B m).
Proof.
  intros w k indices operator closed mono maps G B hB step.
  set(pred:=fun m i x=>G m->P.mem C x(P.app C M(B m)i)).
  set(Z:=mix G B(Tuples.lfpTuple C M w k indices operator)).
  assert(hZ:Tuples.InTupleSpace C M w k indices Z).
  { apply mix_mem;[exact hB|apply(Tuples.lfpTuple_mem C M H)]. }
  assert(hSZ:Tuples.TupleLe C M k indices(Tuples.sepTuple C M w k indices operator pred)Z).
  { intros m hm i hi x hx;destruct(Tuples.mem_app_sepTuple_imp C M H w k indices operator pred m i x hi hx)as[ha hp].
    unfold Z,mix;destruct(P.decide M(G m))as[hg|hg];[exact(hp hg)|exact ha]. }
  assert(ind:forall m,m<k->forall i,P.mem C i(indices m)->forall x,
    P.mem C x(P.app C M(Tuples.lfpTuple C M w k indices operator m)i)->pred m i x).
  { apply(Tuples.lfpTuple_induction C M H w k indices operator closed mono maps pred).
    intros m hm i hi x hx hg;apply(step m hm hg i hi x).
    exact(mono _ _(Tuples.sepTuple_mem C M H w k indices operator pred)hZ hSZ m hm i hi x hx). }
  intros m hm hg i hi x hx;exact(ind m hm i hi x hx hg).
Qed.
End Group.
End TupleGroup.
Print Assumptions TupleGroup.le_on.
