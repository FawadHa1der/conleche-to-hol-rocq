(** BasisLfp.eqLfp: the pinned equality family's constant tuple
    operator. The index tuple collapses at Prop, where both endpoints
    are the proof point. Its carrier and hole fit are derived here. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  Family Tuple TupleTower HoleMono HoleFrame StoredLfpDatum.
Import ListNotations.
Unset Implicit Arguments.
Module StoredEqFamily.
Module D:=StoredLfpDatum.
Section Family.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(name ctor:Name)(level:Level).
Definition fibre(rho:nat->V)(t:V):V:=eqv(rho 0)(TupleTowers.projS C M 0 t).
Definition indices psi rho:=TupleTowers.towerSet C M(Level_eval psi level)
  (TupleTowers.teleOfFields C M H(fun _ _=>P.empty C M)Env_empty psi rho[EBVar 1]).
Definition family psi rho:=Families.famOf C M(fibre rho)(indices psi rho).
Definition datum:D.Data V:={|
  D.frozenEnv:=Env_empty;D.frozenValues:=fun _ _=>P.empty C M;
  D.names:=[name];D.members:=1;D.width:=1;D.level:=fun _=>0;
  D.params:=fun _=>[ESort level;EBVar 0];D.ownParams:=fun _ _=>[ESort level;EBVar 0];
  D.indexFields:=fun _ _=>[EBVar 1];D.indexLevel:=fun _ psi=>Level_eval psi level;
  D.operator:=fun psi rho _ _=>family psi rho;D.injection:=fun _ _ _ _=>P.pt C M;
  D.constructorCount:=fun _=>1;D.constructorName:=fun _ _=>ctor;
  D.fields:=fun _ _ _=>[];D.resultIndices:=fun _ _ _=>[EBVar 1]
|}.
Lemma frame_tail:forall psi rho X,D.frame C M H datum psi rho X 1=rho 0.
Proof. reflexivity. Qed.
Lemma fits:forall psi rho X t c j fs,D.Fits C M H datum psi rho X t c j fs<->
  j=0 /\fs=[] /\rho 0=TupleTowers.projS C M 0 t.
Proof.
  intros psi rho X t c j fs;split.
  - intros[hj[hs hi]];assert(j=0)by(change(j<1)in hj;lia);subst j.
    destruct fs as[|a fs];[|contradiction].
    destruct(hi 0 ltac:(cbn;lia))as[e[he hv]];cbn in he;inversion he;subst e.
    split;[reflexivity|split;[reflexivity|exact hv]].
  - intros[-> [-> he]];split;[change(0<1);lia|split;[exact I|]].
    intros l hl;assert(l=0)by(change(l<1)in hl;lia);subst l.
    exists(EBVar 1);split;[reflexivity|exact he].
Qed.
Lemma maps:forall psi rho,Tuples.MapsTuple C M 0 1(D.indices C M H datum psi rho)(D.operator datum psi rho).
Proof.
  intros psi rho X hX c hc;apply(Families.famOf_mem_famSpace C M H);intros i hi.
  exact(@eqv_mem_univ_zero V ST (rho 0)(TupleTowers.projS C M 0 i)).
Qed.
Lemma closed:forall psi rho,Tuples.IsClosedTuple C M 0 1(D.indices C M H datum psi rho)
  (D.operator datum psi rho)(fun _=>family psi rho).
Proof.
  intros psi rho;split.
  - intros c hc;apply(Families.famOf_mem_famSpace C M H);intros i hi.
    exact(@eqv_mem_univ_zero V ST (rho 0)(TupleTowers.projS C M 0 i)).
  - intros c hc t ht x hx;exact hx.
Qed.
Lemma mono:forall psi rho,Tuples.MonoTuple C M 0 1(D.indices C M H datum psi rho)(D.operator datum psi rho).
Proof. intros psi rho X Y hX hY hle c hc t ht x hx;exact hx. Qed.
Theorem carrier:forall psi rho c t,c<1->P.mem C t(indices psi rho)->
  P.app C M(D.carrier C M H datum psi rho c)t=fibre rho t.
Proof.
  intros psi rho c t hc ht.
  pose proof(Tuples.lfpTuple_eq C M H 0 1(D.indices C M H datum psi rho)(D.operator datum psi rho)
    (ex_intro _ (fun _=>family psi rho)(closed psi rho))(mono psi rho)(maps psi rho)c hc)as he.
  change(family psi rho=D.carrier C M H datum psi rho c)in he;rewrite <-he.
  exact(Families.app_famOf C M H(fibre rho)(indices psi rho)t ht).
Qed.
Theorem fibre_tuple:forall psi rho A a b,P.mem C A(typeU(Level_eval psi level))->P.mem C a A->P.mem C b A->
  fibre(HoleMonotonicity.consList[A;a]rho)(TupleTowers.tupW C M(Level_eval psi level)[b])=eqv a b.
Proof.
  intros psi rho A a b hA ha hb;unfold fibre;change(eqv a(TupleTowers.projS C M 0(TupleTowers.tupW C M(Level_eval psi level)[b]))=eqv a b).
  destruct(Level_eval psi level)as[|u]eqn:hu.
  - assert(ea:a=P.pt C M)by(exact(proj1(P.mem_prop M H A)hA a ha)).
    assert(eb:b=P.pt C M)by(exact(proj1(P.mem_prop M H A)hA b hb)).
    rewrite ea,eb;cbn[TupleTowers.tupW];rewrite(TupleTowers.projS_pt C M H);reflexivity.
  - cbn[TupleTowers.tupW];rewrite(TupleTowers.projS_mkTower C M H [b]0 b eq_refl);reflexivity.
Qed.
End Family.
End StoredEqFamily.
Print Assumptions StoredEqFamily.carrier.
