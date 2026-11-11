(** Stored field, index and hole readings depend on universe assignments
    pointwise. Raw syntax congruence and the actual frozen value support
    suffice; no equality of Name-indexed functions is assumed. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  HoleMono HoleFrame TupleTower StoredLfpDatum StoredLevelSyntax.
Import ListNotations.
Unset Implicit Arguments.
Module StoredUniverseReading.
Section Reading.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variable datum:StoredLfpDatum.Data V.
Hypothesis syntax:StoredLevelSyntax.Holds datum.
Local Abbreviation cv:=(StoredLfpDatum.frozenValues datum).
Local Abbreviation env:=(StoredLfpDatum.frozenEnv datum).
Hypothesis values:forall n phi psi,(forall p,phi p=psi p)->cv n phi=cv n psi.
Variables(phi psi:Name->nat).
Hypothesis equal:forall n,phi n=psi n.
Let raw:=syntax phi psi equal.
Lemma spine:forall fs rho xs,HoleMonotonicity.SpineFit cv env phi rho fs xs<->HoleMonotonicity.SpineFit cv env psi rho fs xs.
Proof.
  induction fs;intros rho[|x xs];cbn[HoleMonotonicity.SpineFit];try tauto.
  rewrite(interp_phi_congr cv values env phi psi a rho equal),IHfs;reflexivity.
Qed.
Lemma hole_reading:forall fs rho(g:list V->V),
  MemberHoleFrames.holeFam C M H cv env phi rho fs g=MemberHoleFrames.holeFam C M H cv env psi rho fs g.
Proof.
  induction fs;intros rho g;[reflexivity|].
  cbn[MemberHoleFrames.holeFam];unfold ST in *;rewrite(interp_phi_congr cv values env phi psi a rho equal).
  apply lamV_congr;intros x inside;apply IHfs.
Qed.
Theorem indices:forall rho c,StoredLfpDatum.indices C M H datum phi rho c=StoredLfpDatum.indices C M H datum psi rho c.
Proof.
  intros rho c;unfold StoredLfpDatum.indices;rewrite(StoredLevelSyntax.index_level datum phi psi raw c),
    (StoredLevelSyntax.index_fields datum phi psi raw c).
  apply(P.ext H);intro z;rewrite!(TupleTowers.towerSet_members C M H);split;intros[xs[fitted same]];exists xs;split;try exact same.
  - apply(TupleTowers.fitsS_fields C M H);apply(spine _ rho xs);apply(TupleTowers.fitsS_fields C M H);exact fitted.
  - apply(TupleTowers.fitsS_fields C M H);apply(spine _ rho xs);apply(TupleTowers.fitsS_fields C M H);exact fitted.
Qed.
Theorem hole:forall rho X c,StoredLfpDatum.holeValue C M H datum phi rho X c=StoredLfpDatum.holeValue C M H datum psi rho X c.
Proof.
  intros rho X c;unfold StoredLfpDatum.holeValue;rewrite(StoredLevelSyntax.index_level datum phi psi raw c),
    (StoredLevelSyntax.index_fields datum phi psi raw c);apply hole_reading.
Qed.
Theorem frame:forall rho X,StoredLfpDatum.frame C M H datum phi rho X=StoredLfpDatum.frame C M H datum psi rho X.
Proof.
  intros rho X;unfold StoredLfpDatum.frame;f_equal;apply map_ext;intro c;apply hole.
Qed.
Theorem fits:forall rho X idx c j fs,
  StoredLfpDatum.Fits C M H datum phi rho X idx c j fs<->StoredLfpDatum.Fits C M H datum psi rho X idx c j fs.
Proof.
  intros rho X idx c j fs;unfold StoredLfpDatum.Fits.
  rewrite(frame rho X),(StoredLevelSyntax.fields datum phi psi raw c j),(StoredLevelSyntax.index_fields datum phi psi raw c),
    (StoredLevelSyntax.results datum phi psi raw c j).
  split;intros[ctor[field result]];split;[exact ctor|split|exact ctor|split].
  - exact(proj1(spine _ _ _)field).
  - intros l bound;destruct(result l bound)as[e[found value]];exists e;split;[exact found|].
    etransitivity;[symmetry;apply(interp_phi_congr cv values);exact equal|exact value].
  - exact(proj2(spine _ _ _)field).
  - intros l bound;destruct(result l bound)as[e[found value]];exists e;split;[exact found|].
    etransitivity;[apply(interp_phi_congr cv values);exact equal|exact value].
Qed.
End Reading.
End StoredUniverseReading.
Print Assumptions StoredUniverseReading.fits.
