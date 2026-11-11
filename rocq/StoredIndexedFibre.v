(** The actual indexed constructor operator satisfies the recorded source
    fibre clause. Typed result spines and their universe bound justify the
    component guard, including independently squashed index universes. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  Family Tuple TupleTower HoleMono HoleFrame IndexedCtor StoredLfpDatum StoredIndexedDatum IndexProjectionGuard.
Import ListNotations.
Unset Implicit Arguments.
Module StoredIndexedFibre.
Module D:=StoredLfpDatum.
Module T:=TupleTowers.
Module IC:=IndexedConstructors.
Module S:=StoredIndexedDatum.
Section Fibre.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(cval:Name->(Name->nat)->V)(names:list Name)
  (level:(Name->nat)->nat)(indexLevel:nat->(Name->nat)->nat)
  (params:list Expr)(ownParams ids:nat->list Expr)
  (fields results:nat->list(list Expr))(ctorName:nat->nat->Name).
Local Abbreviation datum:=(S.datum C M H env cval names level indexLevel params ownParams ids fields results ctorName).
Theorem fibre:forall psi rho X c t,
  T.BoundS C M(indexLevel c psi)(T.teleOfFields C M H cval env psi rho(ids c))->
  (forall j,j<length(fields c)->forall fs,
    HoleMonotonicity.SpineFit cval env psi(D.frame C M H datum psi rho X)(nth j(fields c)[])fs->
    HoleMonotonicity.SpineFit cval env psi rho(ids c)
      (map(interp cval env psi(HoleMonotonicity.consList fs(D.frame C M H datum psi rho X)))(nth j(results c)[])))->
  P.mem C t(D.indices C M H datum psi rho c)->forall x,
  P.mem C x(P.app C M(D.operator datum psi rho X c)t)<->
    exists j fs,D.Fits C M H datum psi rho X t c j fs /\x=D.injection datum psi c j fs.
Proof.
  intros psi rho X c t bound typed ht x.
  change(P.mem C x(P.app C M(IC.operator C M H cval env psi(level psi)(fun c=>indexLevel c psi)
      (S.indices C M H env cval indexLevel ids psi rho)(S.frame C M H env cval names indexLevel ids psi rho)fields results X c)t)<->
    exists j fs,D.Fits C M H datum psi rho X t c j fs /\x=IC.injection C M(level psi)j fs).
  rewrite(IC.operator_fibre C M H cval env psi(level psi)(fun c=>indexLevel c psi)
      (S.indices C M H env cval indexLevel ids psi rho)(S.frame C M H env cval names indexLevel ids psi rho)fields results X c t ht).
  rewrite(IC.blockFibre_members C M H);split.
  - intros[j[fs[xs[hfs[hfit[hi hx]]]]]].
    assert(hj:j<length(fields c))by(apply nth_error_Some;rewrite hfs;discriminate).
    pose proof(nth_error_nth _ _ [] hfs)as he;rewrite <-he in hfit.
    exists j,xs;split;[|exact hx];split;[exact hj|split;[exact hfit|]].
    apply(proj1(IndexProjectionGuard.equation C M H cval env psi(indexLevel c psi)rho(ids c)
      (HoleMonotonicity.consList xs(D.frame C M H datum psi rho X))(nth j(results c)[])t bound
      (typed j hj xs hfit)ht));exact hi.
  - intros[j[xs[[hj[hfit hi]]hx]]].
    exists j,(nth j(fields c)[]),xs;split;[apply nth_error_nth';exact hj|split;[exact hfit|split;[|exact hx]]].
    apply(proj2(IndexProjectionGuard.equation C M H cval env psi(indexLevel c psi)rho(ids c)
      (HoleMonotonicity.consList xs(D.frame C M H datum psi rho X))(nth j(results c)[])t bound(typed j hj xs hfit)ht));exact hi.
Qed.
End Fibre.
End StoredIndexedFibre.
Print Assumptions StoredIndexedFibre.fibre.
