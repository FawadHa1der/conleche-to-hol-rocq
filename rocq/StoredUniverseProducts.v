(** Dependent products over stored indices respect pointwise universe
    equality, including proof-valued domains and fitting leaf functions. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics HoleMono
  RecursiveHypothesis StoredLfpDatum StoredLevelSyntax StoredUniverseReading.
Unset Implicit Arguments.
Module StoredUniverseProducts.
Section Products.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variable datum:StoredLfpDatum.Data V.
Hypothesis syntax:StoredLevelSyntax.Holds datum.
Local Abbreviation cv:=(StoredLfpDatum.frozenValues datum).
Local Abbreviation env:=(StoredLfpDatum.frozenEnv datum).
Lemma values:forall n phi psi,(forall k,phi k=psi k)->cv n phi=cv n psi.
Proof. intros n phi psi same;exact(StoredLevelSyntax.frozen_values datum phi psi(syntax phi psi same)n). Qed.
Variables(phi psi:Name->nat).
Hypothesis equal:forall n,phi n=psi n.
Theorem products:forall fs rho tail tail',
  (forall xs,HoleMonotonicity.SpineFit cv env phi rho fs xs->tail xs=tail' xs)->
  RecursiveHypothesis.piArgs C M H cv env phi rho fs tail=
    RecursiveHypothesis.piArgs C M H cv env psi rho fs tail'.
Proof.
  induction fs as[|f fs ih];intros rho tail tail' same;[apply(same nil I)|].
  cbn[RecursiveHypothesis.piArgs].
  pose proof(interp_phi_congr cv values env phi psi f rho equal)as reading.
  unfold ST in reading;rewrite <-reading;apply piV_congr;intros x member.
  apply ih;intros xs fit;apply same;split;assumption.
Qed.
Theorem indices:forall m rho tail,
  RecursiveHypothesis.piArgs C M H cv env phi rho(StoredLfpDatum.indexFields datum m phi)tail=
    RecursiveHypothesis.piArgs C M H cv env psi rho(StoredLfpDatum.indexFields datum m psi)tail.
Proof.
  intros m rho tail;rewrite(StoredLevelSyntax.index_fields datum phi psi(syntax phi psi equal)m).
  apply products;reflexivity.
Qed.
End Products.
End StoredUniverseProducts.
Print Assumptions StoredUniverseProducts.indices.
