(** Indexed operator accessibility supplies the stronger stored hole-fit
    accessibility, even for arbitrary target tuples. Typed index results
    retain all components through Prop squash, so the old componentwise
    guard survives exactly; no target-membership premise is added. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  Family Tuple Access TupleTower HoleMono HoleFrame IndexedCtor IndexedCtorAccess
  StoredLfpDatum StoredIndexedDatum BoundedTowerProjection.
Import ListNotations.
Unset Implicit Arguments.
Module StoredIndexedAccess.
Module D:=StoredLfpDatum.
Module T:=TupleTowers.
Module IC:=IndexedConstructors.
Module IA:=IndexedConstructorAccess.
Module S:=StoredIndexedDatum.
Section Access.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(cval:Name->(Name->nat)->V)(names:list Name)
  (level:(Name->nat)->nat)(indexLevel:nat->(Name->nat)->nat)
  (params:list Expr)(ownParams ids:nat->list Expr)
  (fields results:nat->list(list Expr))(ctorName:nat->nat->Name).
Local Abbreviation datum:=(S.datum C M H env cval names level indexLevel params ownParams ids fields results ctorName).
Theorem accessible:forall psi rho bound,
  (forall c,c<length names->T.BoundS C M(indexLevel c psi)(T.teleOfFields C M H cval env psi rho(ids c)))->
  (forall X,Tuples.InTupleSpace C M(level psi)(length names)(D.indices C M H datum psi rho)X->
    forall c,c<length names->forall j,j<length(fields c)->forall fs,
    HoleMonotonicity.SpineFit cval env psi(D.frame C M H datum psi rho X)(nth j(fields c)[])fs->
    HoleMonotonicity.SpineFit cval env psi rho(ids c)
      (map(interp cval env psi(HoleMonotonicity.consList fs(D.frame C M H datum psi rho X)))(nth j(results c)[])))->
  IA.FitAcc C M H cval env psi(level psi)(length names)(fun c=>indexLevel c psi)
    (D.indices C M H datum psi rho)(D.frame C M H datum psi rho)fields results bound->
  D.FitAcc C M H datum psi rho bound.
Proof.
  intros psi rho bound bounded typed accessibility X hX c hc t j fs[hj[hsp guard]].
  set(idx:=IC.indexValue C M H cval env psi(indexLevel c psi)
    (HoleMonotonicity.consList fs(D.frame C M H datum psi rho X))(nth j(results c)[])).
  assert(hfit:T.FitsS C(T.teleOfFields C M H cval env psi rho(ids c))
    (map(interp cval env psi(HoleMonotonicity.consList fs(D.frame C M H datum psi rho X)))(nth j(results c)[]))).
  { apply(T.fitsS_fields C M H);exact(typed X hX c hc j hj fs hsp). }
  assert(hidx:P.mem C idx(D.indices C M H datum psi rho c)).
  { apply(T.tupW_mem C M H);exact hfit. }
  assert(hrow:nth_error(fields c)j=Some(nth j(fields c)[])).
  { apply nth_error_nth';exact hj. }
  destruct(accessibility X hX c idx j(nth j(fields c)[])fs hc hidx
    (conj hrow(conj hsp eq_refl)))as[B[g[hB[hg keep]]]].
  exists B,g;split;[exact hB|split;[exact hg|]].
  intros Y hY support;destruct(keep Y hY support)as[hfields[hsp' hindex]].
  split;[exact hj|split;[exact hsp'|]].
  assert(hfit':T.FitsS C(T.teleOfFields C M H cval env psi rho(ids c))
    (map(interp cval env psi(HoleMonotonicity.consList fs(D.frame C M H datum psi rho Y)))(nth j(results c)[]))).
  { apply(T.fitsS_fields C M H);exact(typed Y hY c hc j hj fs hsp'). }
  pose proof(BoundedTowerProjection.injective C M H(indexLevel c psi)_ _ _ _(bounded c hc)hfit' hfit hindex)as same.
  change(map(interp cval env psi(HoleMonotonicity.consList fs(D.frame C M H datum psi rho Y)))(nth j(results c)[])=
    map(interp cval env psi(HoleMonotonicity.consList fs(D.frame C M H datum psi rho X)))(nth j(results c)[]))in same.
  intros l hl;destruct(guard l hl)as[e[he value]];exists e;split;[exact he|].
  pose proof(f_equal(fun xs=>nth_error xs l)same)as component.
  cbn beta in component;change(nth_error(nth j(results c)[])l=Some e)in he.
  rewrite !nth_error_map,he in component;cbn[option_map]in component;injection component as component.
  etransitivity;[exact component|exact value].
Qed.
End Access.
End StoredIndexedAccess.
Print Assumptions StoredIndexedAccess.accessible.
