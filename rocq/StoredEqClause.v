(** The full stored equality clause, derived from the constant equality
    operator, typed parameters, and the pinned former/constructor values. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  Family Tuple Access TupleTower HoleMono SpineModel StoredLfpDatum StoredEqFamily.
Import ListNotations.
Unset Implicit Arguments.
Module StoredEqClause.
Module D:=StoredLfpDatum.
Module E:=StoredEqFamily.
Section Clause.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(name ctor:Name)(level:Level).
Local Abbreviation d:=(E.datum C M H name ctor level).
Lemma parameters:forall psi rho,D.ParameterSat C M H d psi rho->
  P.mem C(rho 1)(typeU(Level_eval psi level)) /\P.mem C(rho 0)(rho 1).
Proof.
  intros psi rho[hrest[hw[hty ha]]];destruct hrest as[_[hwA[htyA hA]]];split;[exact hA|exact ha].
Qed.
Theorem clause:forall acval:Name->(Name->nat)->V,
  (forall psi A a b,P.mem C A(typeU(Level_eval psi level))->P.mem C a A->P.mem C b A->
    SpineModel.apps(acval name psi)[A;a;b]=eqv a b)->
  (forall psi,acval ctor psi=P.pt C M)->D.Clause C M H d acval.
Proof.
  intros acval hleaf hctor;constructor.
  - change(1<=1);lia.
  - intros psi rho hs c hc;destruct(parameters psi rho hs)as[hA ha];split.
    + split;[exact I|split;[exact(@IsTy_of_mem_typeU V ST _ _ hA)|split]].
      * intros;exact(@mem_univ_of_mem_typeU V ST _ _ hA).
      * intros;exact I.
    + split;[exact(@mem_univ_of_mem_typeU V ST _ _ hA)|intros;exact I].
  - intros psi rho hs;apply(E.maps C M H).
  - intros psi rho hs;exists(P.empty C M);split;[intro impossible;exfalso;apply impossible;reflexivity|].
    intros X hX c hc t j fs hf;exists(P.empty C M),(fun _=>(0,(P.pt C M,P.pt C M))).
    split;[intros b hb;exact hb|split].
    + intros b hb;exfalso;exact(P.not_mem_empty M H b hb).
    + intros X' hX' hb;apply(E.fits C M H);apply(E.fits C M H)in hf;exact hf.
  - intros psi rho hs X hX c hc t ht x.
    change(P.mem C x(P.app C M(E.family C M H level psi rho)t)<->
      exists j fs,D.Fits C M H d psi rho X t c j fs /\x=P.pt C M).
    unfold E.family;rewrite(Families.app_famOf C M H _ _ t ht).
    change(x ∈ˢ eqv(rho 0)(TupleTowers.projS C M 0 t)<->
      exists j fs,D.Fits C M H d psi rho X t c j fs /\x=pt).
    rewrite(@mem_eqv_iff V ST);split.
    + intros[hx he];exists 0,[];split;[apply(E.fits C M H);auto|exact hx].
    + intros[j[fs[hf hx]]];apply(E.fits C M H)in hf as[_[_ he]];auto.
  - intros m hm psi rho ps is hp hi;assert(m=0)by(change(m<1)in hm;lia);subst m.
    destruct ps as[|A ps];[contradiction|];destruct hp as[hA hp].
    destruct ps as[|a ps];[contradiction|];destruct hp as[ha hp].
    destruct ps as[|p ps];[|contradiction].
    destruct is as[|b is];[contradiction|];destruct hi as[hb hi].
    destruct is as[|i is];[|contradiction].
    change(P.mem C A(typeU(Level_eval psi level)))in hA.
    change(P.mem C a A)in ha;change(P.mem C b A)in hb.
    rewrite(E.carrier C M H);[|lia|].
    + change(SpineModel.apps(acval name psi)[A;a;b]=E.fibre C M H
        (HoleMonotonicity.consList[A;a]rho)(TupleTowers.tupW C M(Level_eval psi level)[b])).
      rewrite(E.fibre_tuple C M H level psi rho A a b hA ha hb);exact(hleaf psi A a b hA ha hb).
    + apply(TupleTowers.tupW_mem C M H);split;[exact hb|exact I].
  - intros;reflexivity.
  - intros psi impossible;exfalso;apply impossible;reflexivity.
  - intros c hc j psi rho ps fs t hp ht hf.
    change(SpineModel.apps(acval ctor psi)(ps++fs)=P.pt C M);rewrite hctor;apply(@SpineModel.apps_pt V ST).
  - intros;reflexivity.
  - intros;assumption.
  - intros;assumption.
  - intros psi rho hs c hc j hj fs hsp;destruct(parameters psi rho hs)as[hA ha].
    destruct fs as[|a fs];[|contradiction];split;[exact ha|exact I].
  - intros psi impossible;exfalso;apply impossible;reflexivity.
  - intros;reflexivity.
  - intros psi rho hs impossible;exfalso;apply impossible;reflexivity.
Qed.
End Clause.
End StoredEqClause.
Print Assumptions StoredEqClause.clause.
