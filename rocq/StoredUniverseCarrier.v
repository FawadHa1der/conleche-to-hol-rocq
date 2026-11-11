(** The actual stored LFP respects pointwise universe equality.
    Its operator comparison follows from proved constructor fits and
    fibres at satisfying parameter frames, rather than an assumed
    operator congruence or Name-indexed function extensionality. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  Family Tuple HoleMono StoredLfpDatum StoredLevelSyntax StoredUniverseReading.
Import ListNotations.
Unset Implicit Arguments.
Module StoredUniverseCarrier.
Section Carrier.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(datum:StoredLfpDatum.Data V)(cval:Name->(Name->nat)->V).
Hypothesis clause:StoredLfpDatum.Clause C M H datum cval.
Hypothesis syntax:StoredLevelSyntax.Holds datum.
Hypothesis values:forall n phi psi,(forall p,phi p=psi p)->
  StoredLfpDatum.frozenValues datum n phi=StoredLfpDatum.frozenValues datum n psi.
Variables(phi psi:Name->nat).
Hypothesis equal:forall n,phi n=psi n.
Let raw:=syntax phi psi equal.
Lemma injection:forall c j fs,StoredLfpDatum.injection datum phi c j fs=StoredLfpDatum.injection datum psi c j fs.
Proof.
  intros c j fs;pose proof(StoredLevelSyntax.sort datum phi psi raw)as level.
  destruct(StoredLfpDatum.level datum phi)eqn:zero.
  - rewrite(StoredLfpDatum.injection_zero C M H datum cval clause phi zero),
      (StoredLfpDatum.injection_zero C M H datum cval clause psi(eq_sym level));reflexivity.
  - apply(StoredLfpDatum.injection_level_independent C M H datum cval clause);congruence.
Qed.
Lemma typed:forall rho X,
  Tuples.InTupleSpace C M(StoredLfpDatum.level datum phi)(StoredLfpDatum.width datum)(StoredLfpDatum.indices C M H datum phi rho)X->
  Tuples.InTupleSpace C M(StoredLfpDatum.level datum psi)(StoredLfpDatum.width datum)(StoredLfpDatum.indices C M H datum psi rho)X.
Proof.
  intros rho X space c bound;rewrite <-(StoredLevelSyntax.sort datum phi psi raw),
    <-(StoredUniverseReading.indices C M H datum syntax values phi psi equal rho c);exact(space c bound).
Qed.
Theorem operator:forall rho,StoredLfpDatum.ParameterSat C M H datum phi rho->StoredLfpDatum.ParameterSat C M H datum psi rho->forall X,
  Tuples.InTupleSpace C M(StoredLfpDatum.level datum phi)(StoredLfpDatum.width datum)(StoredLfpDatum.indices C M H datum phi rho)X->
  forall c,c<StoredLfpDatum.width datum->StoredLfpDatum.operator datum phi rho X c=StoredLfpDatum.operator datum psi rho X c.
Proof.
  intros rho sat sat' X space c bound;pose proof(typed rho X space)as space'.
  apply(Families.famSpaceIn_ext C M H(Families.strictU C M(StoredLfpDatum.level datum phi))(StoredLfpDatum.indices C M H datum phi rho c)).
  - exact(StoredLfpDatum.maps C M H datum cval clause phi rho sat X space c bound).
  - rewrite(StoredLevelSyntax.sort datum phi psi raw),(StoredUniverseReading.indices C M H datum syntax values phi psi equal rho c).
    exact(StoredLfpDatum.maps C M H datum cval clause psi rho sat' X space' c bound).
  - intros idx inside;assert(inside':P.mem C idx(StoredLfpDatum.indices C M H datum psi rho c)).
    { rewrite <-(StoredUniverseReading.indices C M H datum syntax values phi psi equal rho c);exact inside. }
    apply(P.ext H);intro y;rewrite(StoredLfpDatum.fibre C M H datum cval clause phi rho sat X space c bound idx inside y),
      (StoredLfpDatum.fibre C M H datum cval clause psi rho sat' X space' c bound idx inside' y).
    split;intros[j[fs[fit value]]];exists j,fs;split.
    + exact(proj1(StoredUniverseReading.fits C M H datum syntax values phi psi equal rho X idx c j fs)fit).
    + rewrite <-injection;exact value.
    + exact(proj2(StoredUniverseReading.fits C M H datum syntax values phi psi equal rho X idx c j fs)fit).
    + rewrite injection;exact value.
Qed.
Theorem carrier:forall rho,StoredLfpDatum.ParameterSat C M H datum phi rho->StoredLfpDatum.ParameterSat C M H datum psi rho->
  forall c,c<StoredLfpDatum.width datum->StoredLfpDatum.carrier C M H datum phi rho c=StoredLfpDatum.carrier C M H datum psi rho c.
Proof.
  intros rho sat sat' c bound;unfold StoredLfpDatum.carrier;rewrite <-(StoredLevelSyntax.sort datum phi psi raw).
  apply(Tuples.lfpTuple_congr C M H);[intros;apply(StoredUniverseReading.indices C M H datum syntax values phi psi equal)| |exact bound].
  intros X space m member;exact(operator rho sat sat' X space m member).
Qed.
Lemma candidate_frame:forall theta rho X Y,(forall m,m<StoredLfpDatum.members datum->X m=Y m)->
  StoredLfpDatum.frame C M H datum theta rho X=StoredLfpDatum.frame C M H datum theta rho Y.
Proof.
  intros theta rho X Y same;unfold StoredLfpDatum.frame;f_equal;apply map_ext_in;intros m inside.
  apply in_seq in inside;unfold StoredLfpDatum.holeValue;rewrite(same m ltac:(lia));reflexivity.
Qed.
Theorem fitted:forall rho,StoredLfpDatum.ParameterSat C M H datum phi rho->StoredLfpDatum.ParameterSat C M H datum psi rho->forall idx c j fs,
  StoredLfpDatum.Fits C M H datum phi rho(StoredLfpDatum.carrier C M H datum phi rho)idx c j fs<->
  StoredLfpDatum.Fits C M H datum psi rho(StoredLfpDatum.carrier C M H datum psi rho)idx c j fs.
Proof.
  intros rho sat sat' idx c j fs;rewrite(StoredUniverseReading.fits C M H datum syntax values phi psi equal rho _ idx c j fs).
  unfold StoredLfpDatum.Fits;rewrite(candidate_frame psi rho(StoredLfpDatum.carrier C M H datum phi rho)(StoredLfpDatum.carrier C M H datum psi rho));[reflexivity|].
  intros m member;apply(carrier rho sat sat' m);exact(Nat.lt_le_trans _ _ _ member(StoredLfpDatum.members_first C M H datum cval clause)).
Qed.
End Carrier.
End StoredUniverseCarrier.
Print Assumptions StoredUniverseCarrier.carrier.
Print Assumptions StoredUniverseCarrier.fitted.
