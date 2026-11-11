(** Concrete stored least-fixed-point presentations for constructor-free
    families. Both False and Empty use this construction: the actual
    constant value is the empty set, and the tuple operator has empty
    fibres. No accessibility or semantic container oracle is assumed. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  Family Tuple TupleTower HoleMono SpineModel StoredLfpDatum.
Import ListNotations.
Unset Implicit Arguments.
Module StoredZeroFamily.
Module D:=StoredLfpDatum.
Section Zero.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(name:Name)(level:nat).
Definition indices:V:=TupleTowers.towerSet C M 0(@TupleTowers.tele_nil V).
Definition family:V:=Families.famOf C M(fun _=>P.empty C M)indices.
Definition datum:D.Data V:={|
  D.frozenEnv:=Env_empty;D.frozenValues:=fun _ _=>P.empty C M;
  D.names:=[name];D.members:=1;D.width:=1;D.level:=fun _=>level;
  D.params:=fun _=>[];D.ownParams:=fun _ _=>[];D.indexFields:=fun _ _=>[];
  D.indexLevel:=fun _ _=>0;D.operator:=fun _ _ _ _=>family;
  D.injection:=fun _ _ _ _=>match level with 0=>P.pt C M|S _=>P.empty C M end;
  D.constructorCount:=fun _=>0;D.constructorName:=fun _ _=>NAnon;
  D.fields:=fun _ _ _=>[];D.resultIndices:=fun _ _ _=>[]
|}.
Lemma maps:forall psi rho,Tuples.MapsTuple C M level 1(D.indices C M H datum psi rho)(D.operator datum psi rho).
Proof.
  intros psi rho X hX c hc;change(P.mem C family(Families.famSpace C M level indices)).
  apply(Families.famOf_mem_famSpace C M H);intros;apply(Families.empty_mem_strictU C M H).
Qed.
Lemma closed:forall psi rho,Tuples.IsClosedTuple C M level 1(D.indices C M H datum psi rho)
  (D.operator datum psi rho)(fun _=>family).
Proof.
  intros psi rho;split.
  - intros c hc;apply(Families.famOf_mem_famSpace C M H);intros;apply(Families.empty_mem_strictU C M H).
  - intros c hc t ht x hx;exact hx.
Qed.
Lemma mono:forall psi rho,Tuples.MonoTuple C M level 1(D.indices C M H datum psi rho)(D.operator datum psi rho).
Proof. intros psi rho X Y hX hY hle c hc t ht x hx;exact hx. Qed.
Lemma carrier_empty:forall psi rho c t,c<1->P.mem C t indices->
  P.app C M(D.carrier C M H datum psi rho c)t=P.empty C M.
Proof.
  intros psi rho c t hc ht.
  pose proof(Tuples.lfpTuple_eq C M H level 1(D.indices C M H datum psi rho)(D.operator datum psi rho)
    (ex_intro _ (fun _=>family)(closed psi rho))(mono psi rho)(maps psi rho)c hc)as he.
  change(family=D.carrier C M H datum psi rho c)in he;rewrite <-he.
  exact(Families.app_famOf C M H _ indices t ht).
Qed.
Theorem clause:forall cval:Name->(Name->nat)->V,(forall psi,cval name psi=P.empty C M)->D.Clause C M H datum cval.
Proof.
  intros cval value;constructor.
  - cbn[D.members D.width datum];lia.
  - intros psi rho hs c hc;split;exact I.
  - intros psi rho hs;exact(maps psi rho).
  - intros psi rho hs;exists(P.empty C M);split.
    + intros;apply(Families.empty_mem_tg C M H).
    + intros X hX c hc t j fs[impossible rest];cbn[D.constructorCount datum]in impossible;lia.
  - intros psi rho hs X hX c hc t ht x.
    change(P.mem C x(P.app C M family t)<->
      exists j fs,D.Fits C M H datum psi rho X t c j fs /\ x=D.injection datum psi c j fs).
    unfold family at 1;rewrite(Families.app_famOf C M H _ indices t ht);split.
    + intro hx;exfalso;exact(P.not_mem_empty M H x hx).
    + intros[j[fs[[impossible rest]he]]];cbn[D.constructorCount datum]in impossible;lia.
  - intros m hm psi rho ps is hp hi.
    assert(hm0:m=0)by(cbn[D.members datum]in hm;lia).
    subst m;cbn[D.params D.indexFields datum]in hp,hi.
    destruct ps as[|a ps];[|contradiction];destruct is as[|i is];[|contradiction].
    change(cval name psi=P.app C M(D.carrier C M H datum psi rho 0)(TupleTowers.tupW C M 0 [])).
    rewrite value; symmetry;apply carrier_empty;[lia|].
    apply(TupleTowers.tupW_mem C M H 0 _ (@TupleTowers.tele_nil V)[]);exact I.
  - intros psi hz c j fs;cbn[D.level datum]in hz.
    change((match level with 0=>P.pt C M|S _=>P.empty C M end)=P.pt C M);rewrite hz;reflexivity.
  - intros psi hw c hc j fs j' fs' hj;cbn[D.constructorCount datum]in hj;lia.
  - intros c hc j psi rho ps fs t hp ht[impossible rest];cbn[D.constructorCount datum]in impossible;lia.
  - intros;reflexivity.
  - intros;assumption.
  - intros;assumption.
  - intros psi rho hs c hc j hj;cbn[D.constructorCount datum]in hj;lia.
  - intros psi hw c j fs;cbn[D.level datum]in hw.
    change((match level with 0=>P.pt C M|S _=>P.empty C M end)<>P.pt C M).
    destruct level;[exfalso;apply hw;reflexivity|].
    intro he;exact(P.pt_ne_empty M H(eq_sym he)).
  - intros;reflexivity.
  - intros psi rho hs hw X hX c hc j hj;cbn[D.constructorCount datum]in hj;lia.
Qed.
End Zero.
End StoredZeroFamily.
Print Assumptions StoredZeroFamily.clause.
