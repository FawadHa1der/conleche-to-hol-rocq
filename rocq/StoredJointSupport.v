(** Filter and decode actual source occurrence supports into the joint
    constructor-fit law. No accessibility law is installed as a primitive:
    the input is precisely the finite support returned by the source
    telescope induction, before occurrence filtering. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Family Tuple Access AccessParamGroup
  Syntax Denotes Semantics BlockPositivity NestedPosDeriv HoleMono HoleAcc NestedHolePositions
  StoredLfpDatum StoredFormerSyntax StoredContainerGroup StoredGroupSupport StoredJointAccess TelescopeAgreement.
Import ListNotations.
Unset Implicit Arguments.
Module StoredJointSupport.
Import BlockPositivity.
Section Supports.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(ctx:NestCtx)(cval:Name->(Name->nat)->V)(datum:StoredLfpDatum.Data V).
Hypothesis clause:StoredLfpDatum.Clause C M H datum cval.
Hypothesis syntax:StoredFormerSyntax.Holds env cval datum.
Hypothesis lookup:forall n,ctxFind ctx n=Env_find env n.
Variables(prog:list NestHole)(us:list Level)(ds:list Expr)(grp:list(Name*Expr))(psi:Name->nat)
  (parameters:(nat->V)->nat->V)(valid:(nat->V)->Prop)(r:@HoleMonotonicity.FrameRel V)(bound:(nat->V)->V).
Hypothesis names:length(StoredLfpDatum.names datum)=StoredLfpDatum.members datum.
Hypothesis group:StoredContainerGroup.Facts ctx datum(hiAt ctx(length prog))us ds grp.
Hypothesis count:length ds=length(StoredLfpDatum.params datum psi).
Hypothesis domains:forall rho rho',r rho rho'->forall m,m<StoredLfpDatum.members datum->
  TelescopeAgreement.Equal C M H(StoredLfpDatum.frozenValues datum)(StoredLfpDatum.frozenEnv datum)psi
    (parameters rho)(parameters rho')(StoredLfpDatum.indexFields datum m psi).
Local Abbreviation held:=(StoredGroupSupport.held C M H ctx prog).
Local Abbreviation selected:=(fun m=>m<StoredLfpDatum.members datum).
Local Abbreviation mixed:=(StoredJointAccess.mixed C M H datum psi parameters selected).
Local Abbreviation frame:=(StoredGroupSupport.frame C M H datum grp psi parameters).
Local Abbreviation retain:=(StoredGroupSupport.Retain C M H datum grp psi parameters).
Local Abbreviation newQ:=(NestedHolePositions.Q ctx(rev(NestedPositivity.grpNews us ds(hiAt ctx(length prog))grp)++prog)
  (hiAt ctx(length prog)+length grp)).
Definition Raw:=forall rho X,valid rho->Tuples.InTupleSpace C M(StoredLfpDatum.level datum psi)(StoredLfpDatum.width datum)
  (StoredLfpDatum.indices C M H datum psi(parameters rho))X->forall c,c<StoredLfpDatum.width datum->selected c->forall t,
  P.mem C t(StoredLfpDatum.indices C M H datum psi(parameters rho)c)->forall j xs,
  StoredLfpDatum.Fits C M H datum psi(parameters rho)(mixed rho X)t c j xs->
  exists B(g:V->HoleAccessibility.Occ),Families.Subset C B(bound rho)/\
    (forall b,P.mem C b B->HoleAccessibility.Adm newQ(g b)/\HoleAccessibility.Holds C M H(frame rho X)(g b))/\
    forall rho' Y,r rho rho'->valid rho'->Tuples.InTupleSpace C M(StoredLfpDatum.level datum psi)(StoredLfpDatum.width datum)
      (StoredLfpDatum.indices C M H datum psi(parameters rho'))Y->
      (forall b,P.mem C b B->HoleAccessibility.Holds C M H(frame rho' Y)(g b))->
      StoredLfpDatum.Fits C M H datum psi(parameters rho')(mixed rho' Y)t c j xs.
Lemma retain_transfer:forall rho rho',r rho rho'->forall o,retain rho o->retain rho' o.
Proof.
  intros rho rho' rel[i[xs y]][old|fit];[left;exact old|].
  destruct(Nat.lt_ge_cases i(length grp))as[inside|old];[right|left;exact old].
  apply(TelescopeAgreement.fits C M H(StoredLfpDatum.frozenValues datum)(StoredLfpDatum.frozenEnv datum)psi
    (StoredLfpDatum.indexFields datum(StoredGroupSupport.coordinate datum grp i)psi)(parameters rho)(parameters rho')).
  - apply domains;[exact rel|exact(StoredGroupSupport.coordinate_bound ctx datum prog us ds grp psi names group count i inside)].
  - exact fit.
Qed.
Theorem decoded:Raw->StoredJointAccess.FitJoint C M H datum
  psi parameters valid r held selected bound.
Proof.
  intros raw rho X hp typed c hc member t ht j xs fit.
  destruct(raw rho X hp typed c hc member t ht j xs fit)as[B[g[small[items keep]]]].
  exists(P.sep C M B(fun b=>retain rho(g b))),(fun b=>StoredGroupSupport.decode C M datum grp psi(g b));split.
  - intros b belongs;apply(P.mem_sep M H)in belongs as[belongs retained];exact(small b belongs).
  - split.
    + intros b belongs;apply(P.mem_sep M H)in belongs as[belongs retained].
      exact(StoredGroupSupport.forward C M H ctx cval datum clause prog us ds grp psi parameters names group count rho X(g b)
        (proj1(items b belongs))retained(proj2(items b belongs))).
    + intros rho' Y rel hp' typed' retained_items;apply(keep rho' Y rel hp' typed');intros b belongs.
      destruct(P.decide M(retain rho(g b)))as[retained|discarded].
      * apply(StoredGroupSupport.backward C M H ctx cval datum clause prog us ds grp psi parameters names group count rho' Y(g b)
          (proj1(items b belongs))(retain_transfer rho rho' rel(g b)retained)).
        apply retained_items;apply(P.mem_sep M H);exact(conj belongs retained).
      * exact(StoredGroupSupport.discarded C M H env ctx cval datum clause syntax lookup prog us ds grp psi parameters names group count
          rho rho' X Y(g b)typed typed'(domains rho rho' rel)(proj1(items b belongs))discarded(proj2(items b belongs))).
Qed.
Context(TupleExt:forall f g:nat->V,(forall n,f n=g n)->f=g)(TreeMeta:P.Meta(Accessibility.BT V))
  (OccChoice:P.Meta(V->@HoleAccessibility.Occ V)).
Hypothesis satisfied:forall rho,valid rho->StoredLfpDatum.ParameterSat C M H datum psi(parameters rho).
Theorem carrier:Raw->forall rho,valid rho->forall c,c<StoredLfpDatum.members datum->forall t,
  P.mem C t(StoredLfpDatum.indices C M H datum psi(parameters rho)c)->forall x,
  P.mem C x(P.app C M(StoredLfpDatum.carrier C M H datum psi(parameters rho)c)t)->
  exists B(g:V->HoleAccessibility.Occ),Families.Subset C B(Accessibility.accPaths C M(bound rho))/\
    (forall b,P.mem C b B->HoleAccessibility.Adm(NestedHolePositions.Q ctx prog(hiAt ctx(length prog)))(g b)/\
      HoleAccessibility.Holds C M H rho(g b))/\
    forall rho',r rho rho'->valid rho'->(forall b,P.mem C b B->HoleAccessibility.Holds C M H rho'(g b))->
      P.mem C x(P.app C M(StoredLfpDatum.carrier C M H datum psi(parameters rho')c)t).
Proof.
  intros raw rho hp c member t ht x hx.
  assert(index_equal:forall a b,r a b->forall m,selected m->
    StoredLfpDatum.indices C M H datum psi(parameters a)m=StoredLfpDatum.indices C M H datum psi(parameters b)m).
  { intros a b rel m hm;apply TelescopeAgreement.index_set;exact(domains a b rel m hm). }
  destruct(StoredJointAccess.accessible C M H datum cval clause TupleExt TreeMeta
    (0,([],P.empty C M))OccChoice psi parameters valid r held selected bound satisfied index_equal(decoded raw)
    rho hp c ltac:(pose proof(StoredLfpDatum.members_first C M H datum cval clause);lia)member t ht x hx)
    as[B[g[small[items keep]]]].
  exists B,g;split;[exact small|split;[exact items|]].
  intros rho' rel hp' held';apply(keep rho' rel hp');intros b belongs;split;[exact(proj1(items b belongs))|exact(held' b belongs)].
Qed.
End Supports.
End StoredJointSupport.
Print Assumptions StoredJointSupport.carrier.
