(** The concrete comparison tuple used by the nested frame induction.
    Reached members use the larger parameter instance's least fixed point;
    other coordinates retain the smaller instance. N2 supplies all needed
    domain agreement, and the old source hole relation extends without a
    separate monotonicity or new-hole-order premise. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Family Tuple Access TupleGroup Syntax Denotes Semantics
  BlockPositivity NestedPosDeriv HoleMono FlatPosMono NestedHoleRelation StoredLfpDatum StoredFormerSyntax StoredLfpGroup
  StoredContainerGroup StoredGroupValues StoredGroupMonotoneFrame TelescopeAgreement.
Import ListNotations.
Unset Implicit Arguments.
Module StoredMixedGroup.
Import BlockPositivity.
Section Group.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(ctx:NestCtx)(cval:Name->(Name->nat)->V)(datum:StoredLfpDatum.Data V).
Hypothesis clause:StoredLfpDatum.Clause C M H datum cval.
Hypothesis syntax:StoredFormerSyntax.Holds env cval datum.
Hypothesis lookup:forall n,ctxFind ctx n=Env_find env n.
Variables(prog:list NestHole)(us:list Level)(ds:list Expr)(grp:list(Name*Expr))(psi:Name->nat)
  (parameters:(nat->V)->nat->V)(r:@HoleMonotonicity.FrameRel V).
Hypothesis names:length(StoredLfpDatum.names datum)=StoredLfpDatum.members datum.
Hypothesis group:StoredContainerGroup.Facts ctx datum(hiAt ctx(length prog))us ds grp.
Hypothesis params:length ds=length(StoredLfpDatum.params datum psi).
Hypothesis inherited:FlatPositivityMono.HoleFrame ctx prog(hiAt ctx(length prog))r.
Hypothesis domains:forall rho rho',r rho rho'->forall m,m<StoredLfpDatum.members datum->
  TelescopeAgreement.Equal C M H(StoredLfpDatum.frozenValues datum)(StoredLfpDatum.frozenEnv datum)psi
    (parameters rho)(parameters rho')(StoredLfpDatum.indexFields datum m psi).
Definition mixed rho rho':=TupleGroup.mix M(fun m=>m<StoredLfpDatum.members datum)
  (StoredLfpDatum.carrier C M H datum psi(parameters rho'))(StoredLfpDatum.carrier C M H datum psi(parameters rho)).
Definition larger(rho rho':nat->V):=StoredLfpDatum.carrier C M H datum psi(parameters rho').
Definition Rel:=StoredGroupMonotoneFrame.Rel C M H datum grp psi parameters r mixed larger.
Theorem index_equal:forall rho rho',r rho rho'->forall m,m<StoredLfpDatum.members datum->
  StoredLfpDatum.indices C M H datum psi(parameters rho)m=StoredLfpDatum.indices C M H datum psi(parameters rho')m.
Proof. intros;apply TelescopeAgreement.index_set;apply domains;assumption. Qed.
Theorem mixed_typed:forall rho rho',r rho rho'->
  Tuples.InTupleSpace C M(StoredLfpDatum.level datum psi)(StoredLfpDatum.width datum)
    (StoredLfpDatum.indices C M H datum psi(parameters rho))(mixed rho rho').
Proof.
  intros rho rho' related m bound;unfold mixed,TupleGroup.mix.
  destruct(P.decide M(m<StoredLfpDatum.members datum))as[member|outside].
  - rewrite(index_equal rho rho' related m member);apply(Tuples.lfpTuple_mem C M H);exact bound.
  - apply(Tuples.lfpTuple_mem C M H);exact bound.
Qed.
Theorem selected:forall rho rho' m,m<StoredLfpDatum.members datum->mixed rho rho' m=larger rho rho' m.
Proof. intros;unfold mixed,larger,TupleGroup.mix;destruct(P.decide M(m<StoredLfpDatum.members datum));[reflexivity|contradiction]. Qed.
Theorem frame:FlatPositivityMono.HoleFrame ctx
  (rev(NestedPositivity.grpNews us ds(hiAt ctx(length prog))grp)++prog)
  (hiAt ctx(length prog)+length grp)Rel.
Proof.
  apply(StoredGroupMonotoneFrame.frame C M H env ctx cval datum clause syntax lookup prog us ds grp psi parameters r mixed larger
    names group params inherited).
  - intros rho rho' related;split;[exact(mixed_typed rho rho' related)|apply(Tuples.lfpTuple_mem C M H)].
  - exact domains.
  - intros rho rho' related m member;rewrite(selected rho rho' m member);intros t ht x hx;exact hx.
Qed.
Context(TupleExt:forall f g:nat->V,(forall n,f n=g n)->f=g)(TreeMeta:P.Meta(Accessibility.BT V)).
Theorem grows:forall rho rho',r rho rho'->
  StoredLfpDatum.ParameterSat C M H datum psi(parameters rho)->StoredLfpDatum.ParameterSat C M H datum psi(parameters rho')->
  (forall c,c<StoredLfpDatum.members datum->forall t,P.mem C t(StoredLfpDatum.indices C M H datum psi(parameters rho)c)->forall j xs,
    StoredLfpDatum.Fits C M H datum psi(parameters rho)(mixed rho rho')t c j xs->
    StoredLfpDatum.Fits C M H datum psi(parameters rho')(larger rho rho')t c j xs)->
  forall c,c<StoredLfpDatum.members datum->
  Families.FamLe C M(StoredLfpDatum.indices C M H datum psi(parameters rho)c)
    (StoredLfpDatum.carrier C M H datum psi(parameters rho)c)(StoredLfpDatum.carrier C M H datum psi(parameters rho')c).
Proof.
  intros rho rho' related sat sat' transfer c member.
  apply(StoredLfpGroup.carrier_le_on C M H datum cval clause TupleExt TreeMeta psi(parameters rho)(parameters rho')sat sat'
    (fun m=>m<StoredLfpDatum.members datum));[| | |exact member].
  - intros m bound selected;exact(index_equal rho rho' related m selected).
  - intros m bound selected t index j xs fit;exact(transfer m selected t index j xs fit).
  - pose proof(StoredLfpDatum.members_first C M H datum cval clause);lia.
Qed.
End Group.
End StoredMixedGroup.
Print Assumptions StoredMixedGroup.frame.
Print Assumptions StoredMixedGroup.grows.
