(** ContLeaf: a graded container application supplies its key parameter
    fit and exact LFP fibre reading. The old member's declared telescope,
    rather than a global nonpoint-major assumption, supplies the fits. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics BlockParts
  Family TupleTower HoleMono SpineModel FittedSpine FittedContext StoredLfpDatum StoredFormerSignature.
Import ListNotations.
Unset Implicit Arguments.
Module StoredContainerLeaf.
Module D:=StoredLfpDatum.
Module HM:=HoleMonotonicity.
Module B:=InductiveBlocks.
Lemma strip_prefix:forall fs tail,B.stripPis(length fs)(B.mkPis fs tail)=Some(fs,tail).
Proof. induction fs;intro tail;[reflexivity|cbn[B.mkPis B.stripPis length];rewrite IHfs;reflexivity]. Qed.
Lemma mkPis_append:forall fs gs tail,B.mkPis(fs++gs)tail=B.mkPis fs(B.mkPis gs tail).
Proof. induction fs;intros;[reflexivity|cbn[List.app B.mkPis];f_equal;apply IHfs]. Qed.
Section Leaf.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variable datum:D.Data V.
Variable acval:Name->(Name->nat)->V.
Hypothesis clause:D.Clause C M H datum acval.
Hypothesis signature:StoredFormerSignature.Holds C M H datum acval.
Local Abbreviation cv:=(D.frozenValues datum).
Local Abbreviation env:=(D.frozenEnv datum).
Theorem key_fit:forall m,m<D.members datum->forall psi rho ps is,
  length ps=length(D.params datum psi)->length is=length(D.indexFields datum m psi)->
  SpineModel.Slots(acval(D.member datum m)psi)(ps++is)->
  IsTy(SpineModel.apps(acval(D.member datum m)psi)(ps++is))->
  HM.SpineFit cv env psi rho(D.params datum psi)ps /\
  HM.SpineFit cv env psi(HM.consList ps rho)(D.indexFields datum m psi)is /\
  D.ParameterSat C M H datum psi(HM.consList ps rho).
Proof.
  intros m hm psi rho ps is hp hi slots typed.
  destruct(signature m hm psi rho)as[tail[wd member]].
  assert(hpown:length ps=length(D.ownParams datum m psi)).
  { rewrite(D.parameter_length C M H datum acval clause m hm psi);exact hp. }
  assert(fit:HM.SpineFit cv env psi rho(D.ownParams datum m psi++D.indexFields datum m psi)(ps++is)).
  { apply(FittedSpine.typed cv env psi _ _ rho tail(acval(D.member datum m)psi));
      [rewrite!length_app,hpown,hi;reflexivity|exact slots|exact(IsTy_ne_pt typed)|exact wd|exact member]. }
  destruct(FittedSpine.append_inv cv env psi _ _ _ _ rho hpown fit)as[ownfit indexfit].
  rewrite mkPis_append in wd.
  pose proof(FittedContext.closed cv env psi _ _ _ _(strip_prefix(D.ownParams datum m psi)(B.mkPis(D.indexFields datum m psi)tail))
    rho ps wd ownfit)as ownsat.
  pose proof(D.parameter_sat_inv C M H datum acval clause m hm psi _ ownsat)as sat.
  split;[exact(FittedSpine.fixed cv env psi _ ps rho hp sat)|exact(conj indexfit sat)].
Qed.
Theorem key_leaf:forall m,m<D.members datum->forall psi rho ps is,
  length ps=length(D.params datum psi)->length is=length(D.indexFields datum m psi)->
  SpineModel.Slots(acval(D.member datum m)psi)(ps++is)->
  IsTy(SpineModel.apps(acval(D.member datum m)psi)(ps++is))->
  D.ParameterSat C M H datum psi(HM.consList ps rho) /\
  HM.SpineFit cv env psi(HM.consList ps rho)(D.indexFields datum m psi)is /\
  P.mem C(TupleTowers.tupW C M(D.indexLevel datum m psi)is)(D.indices C M H datum psi(HM.consList ps rho)m) /\
  SpineModel.apps(acval(D.member datum m)psi)(ps++is)=
    P.app C M(D.carrier C M H datum psi(HM.consList ps rho)m)(TupleTowers.tupW C M(D.indexLevel datum m psi)is).
Proof.
  intros m hm psi rho ps is hp hi slots typed.
  destruct(key_fit m hm psi rho ps is hp hi slots typed)as[fit[indexfit sat]].
  split;[exact sat|split;[exact indexfit|split]].
  - apply(TupleTowers.tupW_mem C M H);apply(TupleTowers.fitsS_fields C M H);exact indexfit.
  - exact(D.leaf C M H datum acval clause m hm psi rho ps is fit indexfit).
Qed.
End Leaf.
End StoredContainerLeaf.
Print Assumptions StoredContainerLeaf.key_leaf.
