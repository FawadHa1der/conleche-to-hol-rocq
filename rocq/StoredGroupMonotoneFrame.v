(** The source hole relation extended by a reached stored group. Its new
    hole orders follow from actual frozen index-telescope agreement and
    tuple fibre orders; old root and active-frame coordinates are retained. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  Family Tuple SpineModel BlockPositivity NestedPosDeriv HoleMono FlatPosMono NestedHoleRelation
  StoredLfpDatum StoredFormerSyntax StoredContainerGroup StoredGroupCoordinates StoredGroupValues StoredGroupArity
  StoredContainerOrder TelescopeAgreement.
Import ListNotations.
Unset Implicit Arguments.
Module StoredGroupMonotoneFrame.
Import BlockPositivity.
Section Frames.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(ctx:NestCtx)(cval:Name->(Name->nat)->V)(datum:StoredLfpDatum.Data V).
Hypothesis clause:StoredLfpDatum.Clause C M H datum cval.
Hypothesis syntax:StoredFormerSyntax.Holds env cval datum.
Hypothesis lookup:forall n,ctxFind ctx n=Env_find env n.
Variables(prog:list NestHole)(us:list Level)(ds:list Expr)(grp:list(Name*Expr))(psi:Name->nat)
  (parameters:(nat->V)->nat->V)(r:@HoleMonotonicity.FrameRel V)
  (small large:(nat->V)->(nat->V)->nat->V).
Hypothesis names:length(StoredLfpDatum.names datum)=StoredLfpDatum.members datum.
Hypothesis group:StoredContainerGroup.Facts ctx datum(hiAt ctx(length prog))us ds grp.
Hypothesis params:length ds=length(StoredLfpDatum.params datum psi).
Hypothesis inherited:FlatPositivityMono.HoleFrame ctx prog(hiAt ctx(length prog))r.
Hypothesis typed:forall rho rho',r rho rho'->
  Tuples.InTupleSpace C M(StoredLfpDatum.level datum psi)(StoredLfpDatum.width datum)
    (StoredLfpDatum.indices C M H datum psi(parameters rho))(small rho rho')/\
  Tuples.InTupleSpace C M(StoredLfpDatum.level datum psi)(StoredLfpDatum.width datum)
    (StoredLfpDatum.indices C M H datum psi(parameters rho'))(large rho rho').
Hypothesis domains:forall rho rho',r rho rho'->forall m,m<StoredLfpDatum.members datum->
  TelescopeAgreement.Equal C M H(StoredLfpDatum.frozenValues datum)(StoredLfpDatum.frozenEnv datum)psi
    (parameters rho)(parameters rho')(StoredLfpDatum.indexFields datum m psi).
Hypothesis order:forall rho rho',r rho rho'->forall m,m<StoredLfpDatum.members datum->
  Families.FamLe C M(StoredLfpDatum.indices C M H datum psi(parameters rho)m)(small rho rho' m)(large rho rho' m).
Definition smallValues rho rho':=StoredGroupValues.values C M H datum psi grp(parameters rho)(small rho rho').
Definition largeValues rho rho':=StoredGroupValues.values C M H datum psi grp(parameters rho')(large rho rho').
Definition Rel:=NestedHoleRelation.extend r smallValues largeValues.
Theorem frame:FlatPositivityMono.HoleFrame ctx
  (rev(NestedPositivity.grpNews us ds(hiAt ctx(length prog))grp)++prog)
  (hiAt ctx(length prog)+length grp)Rel.
Proof.
  set(news:=NestedPositivity.grpNews us ds(hiAt ctx(length prog))grp).
  assert(count:length news=length grp)by(unfold news,NestedPositivity.grpNews;apply length_map).
  rewrite <-count;apply NestedHoleRelation.append;[exact inherited| | |].
  - intros;unfold smallValues;rewrite StoredGroupValues.length_values;exact(eq_sym count).
  - intros;unfold largeValues;rewrite StoredGroupValues.length_values;exact(eq_sym count).
  - intros rho rho' related i key found xs size.
    unfold news,NestedPositivity.grpNews in found;rewrite nth_error_map in found.
    destruct(nth_error grp i)as[p|]eqn:entry;[inversion found;subst key|discriminate].
    destruct(StoredGroupCoordinates.selected V ctx datum _ _ _ _ names group i p entry)as[_[bound name]].
    destruct(typed rho rho' related)as[left right].
    change(forall x,P.mem C x(SpineModel.apps(nth i(StoredGroupValues.values C M H datum psi grp(parameters rho)(small rho rho'))(P.pt C M))xs)->
      P.mem C x(SpineModel.apps(nth i(StoredGroupValues.values C M H datum psi grp(parameters rho')(large rho rho'))(P.pt C M))xs)).
    rewrite(nth_error_nth _ _ (P.pt C M)(StoredGroupValues.selected C M H datum psi grp(parameters rho)(small rho rho')i p entry)),
      (nth_error_nth _ _ (P.pt C M)(StoredGroupValues.selected C M H datum psi grp(parameters rho')(large rho rho')i p entry)).
    apply(StoredContainerOrder.holes C M H datum psi(parameters rho)(parameters rho')(small rho rho')(large rho rho')(StoredGroupCoordinates.index datum(fst p))
      ltac:(pose proof(StoredLfpDatum.members_first C M H datum cval clause);lia)left right(domains _ _ related _ bound)(order _ _ related _ bound)).
    change(length xs=nestArity ctx(fst p)-length ds)in size.
    rewrite(StoredGroupArity.group C M H env ctx cval datum clause syntax lookup _ _ _ _ names group psi params p(nth_error_In _ _ entry))in size.
    exact size.
Qed.
End Frames.
End StoredGroupMonotoneFrame.
Print Assumptions StoredGroupMonotoneFrame.frame.
