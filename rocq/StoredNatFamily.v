(** BasisLfp.natLfp_clause, with every fibre, strictness, leastness,
    constructor and accessibility obligation derived from the primitive
    foundation. The three named value equations are the installed basis
    values, not an assumed LFP clause. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  Family Omega NatModel SpineModel HoleMono StoredLfpDatum StoredUnaryFamily
  StoredUnaryClause StoredNatFibre StoredNatFits.
Import ListNotations.
Unset Implicit Arguments.
Module StoredNatFamily.
Module D:=StoredLfpDatum.
Module N:=StoredNatFits.
Section NatFamily.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(name zeroName succName:Name).
Definition ctor(j:nat):Name:=match j with 0=>zeroName|S _=>succName end.
Definition datum:D.Data V:=StoredUnaryFamily.datum C M name(fun _=>1)
  (StoredNatFibre.fibre C M)(N.injection C M)2 ctor N.fields.
Theorem clause:forall acval:Name->(Name->nat)->V,
  (forall psi,acval name psi=Ordinals.omega C M)->
  (forall psi,acval zeroName psi=P.empty C M)->
  (forall psi,acval succName psi=@NatValues.natSuccV V C M H)->D.Clause C M H datum acval.
Proof.
  intros acval hleaf hzero hsucc;unfold datum.
  apply(StoredUnaryClause.clause C M H name(fun _=>1)(StoredNatFibre.fibre C M)
    (N.injection C M)2 ctor N.fields(N.fits C)(N.holes C M H)acval(fun _=>Ordinals.omega C M)).
  - intros psi S hs;apply(StoredNatFibre.maps C M H 1);[discriminate|exact hs].
  - exact(N.fibre C M H).
  - intro psi;apply(Families.mem_strictU_pos C M H 1 _ ltac:(discriminate));split.
    + exact(@Ordinals.omega_mem_tg V C M H 1 ltac:(discriminate)).
    + exact(@NatValues.strict_omega V C M H).
  - intro;apply(StoredNatFibre.omega_closed C M H).
  - intros psi S hs closed;exact(StoredNatFibre.least C M H S closed).
  - exact hleaf.
  - intros psi impossible;discriminate.
  - intros psi hw;apply(N.injective C M H).
  - intros psi hw;apply(N.nonpoint C M H).
  - intros j hj psi rho fs hsp.
    assert(hfit:N.fits C(Ordinals.omega C M)j fs).
    { apply(proj2(N.holes C M H psi rho(Ordinals.omega C M)j fs));split;assumption. }
    destruct hfit as[[-> ->]|[-> [n[-> hn]]]].
    + change(acval zeroName psi=P.empty C M);apply hzero.
    + change(P.app C M(acval succName psi)n=Ordinals.vsucc C n);rewrite hsucc.
      exact(@NatValues.natSuccV_app V C M H n hn).
  - intros psi rho S hw hs j hj;destruct j;[exact I|].
    apply(Families.mem_strictU_pos C M H 1 _ ltac:(discriminate))in hs as[hsmall hstrict].
    split;[exact I|split;[right;exact hstrict|split;[intros;exact hsmall|intros;exact I]]].
  - intro psi;destruct(N.accessible C M H)as[A[hA hf]];exists A;split;[intros;exact hA|exact hf].
Qed.
End NatFamily.
End StoredNatFamily.
Print Assumptions StoredNatFamily.clause.
