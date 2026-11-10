(** Field computation for the constructed constructor value. The exact
    curried definition has only its injection and two off-domain outcomes;
    nonpoint field evaluation rules out both off-domain outcomes. Thus no
    inferred argument typing or positivity of the payload is assumed. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Semantics SpineModel ProjectionPoint
  BlockPositivity FlatBlockAccess CurriedConstructorInstall ConstructorApplicationShape IndexedCtor TupleTower TaggedSum Omega SourceProjectionTypes.
Import ListNotations.
Unset Implicit Arguments.
Module ConstructorFieldValue.
Section Values.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Lemma first_empty:P.sfst C M(P.empty C M)=P.pt C M.
Proof.
  unfold P.sfst;destruct(P.decide M(exists a b,P.empty C M=P.kpair C a b))as[[a[b he]]|hn].
  - exfalso;exact(P.kpair_ne_empty M H a b(eq_sym he)).
  - reflexivity.
Qed.
Lemma rest_empty:P.ssnd C M(P.empty C M)=P.pt C M.
Proof.
  unfold P.ssnd;destruct(P.decide M(exists a b,P.empty C M=P.kpair C a b))as[[a[b he]]|hn].
  - exfalso;exact(P.kpair_ne_empty M H a b(eq_sym he)).
  - reflexivity.
Qed.
Lemma point:forall i,field i(P.pt C M)=P.pt C M.
Proof. exact(@field_pt V ST(@ProjectionPoint.from_core V C M H)). Qed.
Lemma empty:forall i,field i(P.empty C M)=P.pt C M.
Proof.
  intros[|i];cbn[field];[exact first_empty|].
  change(field i(P.ssnd C M(P.empty C M))=P.pt C M);rewrite rest_empty;apply point.
Qed.
Lemma projection:forall i x,field i x=TupleTowers.projS C M i x.
Proof. induction i;intros;cbn[field TupleTowers.projS];[reflexivity|apply IHi]. Qed.
Lemma injection:forall w j xs i,i<length xs->
  field(S i)(IndexedConstructors.injection C M w j xs)<>pt->
  field(S i)(IndexedConstructors.injection C M w j xs)=nth i xs pt.
Proof.
  intros[|w]j xs i hi hn.
  - exfalso;apply hn;change(field(S i)pt=pt);apply point.
  - change(field i(P.ssnd C M(P.kpair C (Ordinals.vnat C M j) (TupleTowers.mkTower C M(xs++[P.pt C M]))))=nth i xs pt).
    rewrite(P.ssnd_kpair M H),projection.
    apply(TupleTowers.projS_mkTower C M H).
    rewrite nth_error_app1 by exact hi;apply nth_error_nth';exact hi.
Qed.
Theorem curried:forall cval env phi ctx w u ids data base pds m j ps xs i,
  length ps=length pds->length xs=length(nth j(FlatBlockAccessibility.fields ctx data m)[])->
  i<length xs->
  field(S i)(SpineModel.apps(CurriedConstructorInstallation.curried C M H cval env phi ctx w u ids data base pds m j)(ps++xs))<>pt->
  field(S i)(SpineModel.apps(CurriedConstructorInstallation.curried C M H cval env phi ctx w u ids data base pds m j)(ps++xs))=nth i xs pt.
Proof.
  intros cval env phi ctx w u ids data base pds m j ps xs i hp hx hi hn.
  destruct(ConstructorApplicationShape.full C M H cval env phi ctx w u ids data base pds m j ps xs hp hx)as[he|[he|he]];
    unfold ST in he,hn|-*;rewrite he in hn|-*.
  - exact(injection w j xs i hi hn).
  - exfalso;exact(hn(empty(S i))).
  - exfalso;apply hn;apply point.
Qed.
Lemma nth_rest:forall n xs i,nth i(skipn n xs)pt=nth(n+i)xs pt.
Proof.
  induction n;intros xs i;[reflexivity|destruct xs;cbn[skipn nth Nat.add];[destruct i;reflexivity|apply IHn]].
Qed.
Theorem named:forall cval env ctx w u ids data base pds m j next nextval name ctor np nf,
  Env_find next name=Some(CICtor ctor np nf)->length pds=np->
  length(nth j(FlatBlockAccessibility.fields ctx data m)[])=nf->
  (forall psi,nextval name psi=CurriedConstructorInstallation.curried C M H cval env psi ctx(w psi)(u psi)ids data base pds m j)->
  forall phi us xs i,length xs=np+nf->i<nf->
  field(S i)(SpineModel.apps(SourceProjectionTypes.head nextval next phi name us)xs)<>pt->
  field(S i)(SpineModel.apps(SourceProjectionTypes.head nextval next phi name us)xs)=nth(np+i)xs pt.
Proof.
  intros cval env ctx w u ids data base pds m j next nextval name ctor np nf hf hp hn assigned phi us xs i hx hi hne.
  unfold SourceProjectionTypes.head in hne|-*;cbn[interp]in hne|-*;rewrite hf in hne|-*;
    cbn[toConstantVal]in hne|-*;rewrite assigned in hne|-*.
  pose proof(curried cval env(Level_substFn phi(cv_lparams ctor)us)ctx
    (w(Level_substFn phi(cv_lparams ctor)us))(u(Level_substFn phi(cv_lparams ctor)us))ids data base pds m j
    (firstn np xs)(skipn np xs)i)as hc.
  rewrite firstn_skipn in hc.
  rewrite <-(nth_rest np xs i).
  apply hc.
  - rewrite firstn_length,hx,hp;lia.
  - rewrite skipn_length,hx,hn;lia.
  - rewrite skipn_length,hx;lia.
  - exact hne.
Qed.
End Values.
End ConstructorFieldValue.
Print Assumptions ConstructorFieldValue.curried.

Print Assumptions ConstructorFieldValue.named.
