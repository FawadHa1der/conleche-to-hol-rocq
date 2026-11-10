(** The existing indexed constructor operator is a nested-recursion
    clause, with exactly the same least tuple and constructor injections.
    The fibre law is proved from the actual tagged-sum construction.
    Positivity/accessibility supplies the three explicit operator laws;
    no clause or equality of carriers is postulated. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  Tuple IndexedCtor ConstructorDecoding NestedClause.
Import ListNotations.
Unset Implicit Arguments.
Module IndexedClause.
Module N:=NestedClause.
Section Clause.
Context{V F:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Variables(cval:Name->(Name->nat)->V)(env:Env)(phi:Name->nat)(w k:nat)(u:nat->nat)
  (indices:nat->V)(frame:F->(nat->V)->nat->V)(fields results:nat->list(list Expr)).
Definition presentation:N.Clause V F:={|
  N.level:=w;N.width:=k;N.indices:=indices;
  N.operator:=fun rho=>IndexedConstructors.operator C M H cval env phi w u indices(frame rho)fields results;
  N.fits:=fun rho X t c j xs=>ConstructorDecoding.Fit C M H cval env phi u(frame rho)fields results X c t j xs;
  N.injection:=fun c j xs=>IndexedConstructors.injection C M w j xs
|}.
Lemma carrier_same:forall rho,
  N.carrier C M presentation rho=
  IndexedConstructors.carrier C M H cval env phi w k u indices(frame rho)fields results.
Proof. reflexivity. Qed.
Theorem fibre:forall rho X c t x,
  P.mem C t(indices c)->
  P.mem C x(P.app C M(N.operator presentation rho X c)t)<->
  exists j xs,N.fits presentation rho X t c j xs /\x=N.injection presentation c j xs.
Proof.
  intros rho X c t x ht;cbn[N.operator N.fits N.injection presentation].
  rewrite(IndexedConstructors.operator_fibre C M H cval env phi w u indices(frame rho)fields results X c t ht),
    (IndexedConstructors.blockFibre_members C M H).
  split.
  - intros[j[fs[xs[hfs[hfit[hidx he]]]]]];exists j,xs;split;[unfold ConstructorDecoding.Fit|exact he].
    split;[apply nth_error_Some;rewrite hfs;discriminate|split;[rewrite(nth_error_nth _ _ [] hfs);exact hfit|exact hidx]].
  - intros[j[xs[[hj[hfit hidx]]he]]];exists j,(nth j(fields c)[]),xs;
      split;[apply nth_error_nth';exact hj|auto].
Qed.
Theorem ok:forall rho,
  Tuples.MonoTuple C M w k indices(IndexedConstructors.operator C M H cval env phi w u indices(frame rho)fields results)->
  Tuples.MapsTuple C M w k indices(IndexedConstructors.operator C M H cval env phi w u indices(frame rho)fields results)->
  (exists L,Tuples.IsClosedTuple C M w k indices(IndexedConstructors.operator C M H cval env phi w u indices(frame rho)fields results)L)->
  N.OkAt C M presentation rho.
Proof.
  intros rho hm hp hc;constructor;[exact hm|exact hp|exact hc|].
  intros X hX c hcb t ht x;apply fibre;exact ht.
Qed.
End Clause.
End IndexedClause.
Print Assumptions IndexedClause.ok.
