(** Model/Env/BlockLfpMono.lean: growth of an instantiated stored container
    on its reached group. Index sets need agree only on that group. The
    required operator monotonicity and closed tuple are derived from the
    recorded fit accessibility. TupleExt/TreeMeta stay explicit. *)
From ConLeche Require Import Primitive SetTheory CoreBridge Family Tuple Access TupleGroup Syntax StoredLfpDatum StoredLfpAccess.
Unset Implicit Arguments.
Module StoredLfpGroup.
Module D:=StoredLfpDatum.
Section Group.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Variable datum:D.Data V.
Variable acval:Name->(Name->nat)->V.
Hypothesis clause:D.Clause C M H datum acval.
Context(TupleExt:forall f g:nat->V,(forall n,f n=g n)->f=g)(TreeMeta:P.Meta(Accessibility.BT V)).
Theorem carrier_le_on:forall psi rho rho',D.ParameterSat C M H datum psi rho->D.ParameterSat C M H datum psi rho'->
  forall G:nat->Prop,
  (forall m,m<D.width datum->G m->D.indices C M H datum psi rho m=D.indices C M H datum psi rho' m)->
  (forall m,m<D.width datum->G m->forall t,P.mem C t(D.indices C M H datum psi rho m)->forall j fs,
    D.Fits C M H datum psi rho
      (TupleGroup.mix M G(D.carrier C M H datum psi rho')(D.carrier C M H datum psi rho))t m j fs->
    D.Fits C M H datum psi rho'(D.carrier C M H datum psi rho')t m j fs)->
  forall m,m<D.width datum->G m->Families.FamLe C M(D.indices C M H datum psi rho m)
    (D.carrier C M H datum psi rho m)(D.carrier C M H datum psi rho' m).
Proof.
  intros psi rho rho' hs hs' G hidx hwalk.
  set(B:=TupleGroup.mix M G(D.carrier C M H datum psi rho')(D.carrier C M H datum psi rho)).
  assert(hB:Tuples.InTupleSpace C M(D.level datum psi)(D.width datum)(D.indices C M H datum psi rho)B).
  { intros m hm;unfold B,TupleGroup.mix;destruct(P.decide M(G m))as[hg|hg].
    - rewrite(hidx m hm hg);exact(Tuples.lfpTuple_mem C M H _ _ _ _ m hm).
    - exact(Tuples.lfpTuple_mem C M H _ _ _ _ m hm). }
  assert(hZ:TupleGroup.mix M G B(D.carrier C M H datum psi rho)=B).
  { apply TupleExt;intro m;unfold B,TupleGroup.mix;destruct(P.decide M(G m));reflexivity. }
  assert(hle:forall m,m<D.width datum->G m->Families.FamLe C M(D.indices C M H datum psi rho m)
    (D.carrier C M H datum psi rho m)(B m)).
  { apply(TupleGroup.le_on C M H _ _ _ _
      (StoredLfpAccess.closed C M H datum acval clause TupleExt TreeMeta psi rho hs)
      (StoredLfpAccess.monotone C M H datum acval clause psi rho hs)
      (D.maps C M H datum acval clause psi rho hs)G B hB).
    intros m hm hg t ht x hx.
    change(P.mem C x(P.app C M(D.operator datum psi rho(TupleGroup.mix M G B(D.carrier C M H datum psi rho))m)t))in hx.
    rewrite hZ in hx.
    destruct(proj1(D.fibre C M H datum acval clause psi rho hs B hB m hm t ht x)hx)as[j[fs[hfit he]]].
    assert(ht':P.mem C t(D.indices C M H datum psi rho' m))by(rewrite <-(hidx m hm hg);exact ht).
    assert(hout:P.mem C x(P.app C M(D.carrier C M H datum psi rho' m)t)).
    { apply(Tuples.lfpTuple_closed C M H _ _ _ _
        (StoredLfpAccess.closed C M H datum acval clause TupleExt TreeMeta psi rho' hs')
        (StoredLfpAccess.monotone C M H datum acval clause psi rho' hs')
        (D.maps C M H datum acval clause psi rho' hs')m hm t ht').
      apply(proj2(D.fibre C M H datum acval clause psi rho' hs' _ (Tuples.lfpTuple_mem C M H _ _ _ _)m hm t ht' x)).
      exists j,fs;split;[exact(hwalk m hm hg t ht j fs hfit)|exact he]. }
    unfold B,TupleGroup.mix;destruct(P.decide M(G m));[exact hout|contradiction]. }
  intros m hm hg;pose proof(hle m hm hg)as h;unfold B,TupleGroup.mix in h;destruct(P.decide M(G m));[exact h|contradiction].
Qed.
End Group.
End StoredLfpGroup.
Print Assumptions StoredLfpGroup.carrier_le_on.
