(** Indexed structure-rescue guards and the pure projection-node builder
    used by actual cached major preparation. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From ConLeche Require Import Syntax BlockInstall SourceIndex MajorPreparation CachedState.
Import ListNotations.
Unset Implicit Arguments.
Module CachedMajorGuards.
Import BlockInstallation CachedState.
Definition towerSlotsAllF fe T nF:=forallb(fun j=>isSome(SourceIndex.findProj fe T j))(seq 0 nF).
Definition andRescueSlotsF fe ctor nP ust:=forallb(fun j=>match SourceIndex.findProj fe MajorPreparation.andName j with
  |Some e=>Name_eqb(pe_ctor e)ctor&&(pe_numParams e=?nP)&&(pe_numFields e=?2)&&MajorPreparation.entryFireOk e ust
  |None=>false end)(seq 0 2).
Fixpoint projNodesI T b ns:CheckCM(list Expr):=match ns with
  |[]=>retC[]|i::rest=>bindC(projNodesI T b rest)(fun rs=>retC(EProj T i b::rs))end.
Lemma projection_nodes:forall ns T b s,projNodesI T b ns s=ret(map(fun i=>EProj T i b)ns,s).
Proof. induction ns;intros;[reflexivity|cbn[projNodesI];unfold bindC;rewrite IHns;reflexivity]. Qed.
Theorem tower:forall fe env,(forall n i,SourceIndex.findProj fe n i=Env_findProj env n i) ->
  forall T nF,towerSlotsAllF fe T nF=MajorPreparation.towerSlotsAll env T nF.
Proof.
  intros fe env hp T nF;unfold towerSlotsAllF,MajorPreparation.towerSlotsAll.
  induction(seq 0 nF);[reflexivity|cbn[forallb];rewrite hp,IHl;reflexivity].
Qed.
Theorem and_slots:forall fe env,(forall n i,SourceIndex.findProj fe n i=Env_findProj env n i) ->
  forall ctor nP us,andRescueSlotsF fe ctor nP us=MajorPreparation.andRescueSlots env ctor nP us.
Proof. intros;unfold andRescueSlotsF,MajorPreparation.andRescueSlots;cbn[seq forallb];rewrite !H;reflexivity. Qed.
End CachedMajorGuards.
Print Assumptions CachedMajorGuards.tower.
