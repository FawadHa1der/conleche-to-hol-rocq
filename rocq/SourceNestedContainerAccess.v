(** Read the actual nested container fibre from its constructed frame
    support. Every support occurrence is shifted to the caller context;
    indices use their executed no-hole guards. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  Family BlockInstall BlockPositivity OpenTyping HoleMono FlatPosMono SourceFrame
  ParameterContextBridge SourceFramedReading SourceSpines NestedContextPrefix
  NestedSubstitutionReading NestedHoleRelation StoredLfpDatum StoredFormerSignature
  SourcePreservingContainerLeaf LevelCompare Tuple TupleTower HoleAcc FlatPosAcc
  NestedAccMotive NestedFrameAccessibility NestedAccRestriction NestedComparableRelation.
Import ListNotations.
Unset Implicit Arguments.
Module SourceNestedContainerAccess.
Import BlockInstallation BlockPositivity OpenTyping.
Section Leaf.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(model:EnvModel env)(phi:Name->nat)(ctx:NestCtx)(datum:StoredLfpDatum.Data V).
Local Abbreviation cval:=(em_cval model).
Hypothesis clause:StoredLfpDatum.Clause C M H datum cval.
Hypothesis signature:StoredFormerSignature.Holds C M H datum cval.
Variables(m:nat)(cv:ConstantVal)(caps:IndCaps).
Hypothesis member:m<StoredLfpDatum.members datum.
Hypothesis lookup:Env_find env(StoredLfpDatum.member datum m)=Some(CIInd cv caps).
Hypothesis identity:forall psi,cval(StoredLfpDatum.member datum m)(Level_substFn psi(cv_lparams cv)(map LParam(cv_lparams cv)))=cval(StoredLfpDatum.member datum m)psi.
Theorem leaf:forall prog active d hi us ds ids term w,
  active=prog\/active=[]->hi=hiAt ctx(length active)->hi<=d->hiAt ctx(length prog)<=d->
  term=mkAppN(EConst(StoredLfpDatum.member datum m)us)(ds++ids)->
  Forall(SourceFrame.WScoped hi)ds->
  (forall a,In a ids->nestOcc(ctxNames ctx)(ctxNumParams ctx)(hiAt ctx(length prog))a=false)->
  let psi:=UniverseCompare.substFn phi(cv_lparams cv)us in
  length ds=length(StoredLfpDatum.params datum psi)->length ids=length(StoredLfpDatum.indexFields datum m psi)->
  StoredLfpDatum.level datum psi=w->
  forall q r,FlatPositivityAcc.AccHoleFrame ctx prog d q r->SourceFramedReading.On env model phi r d term->
  NestedComparableRelation.Symmetric r->
  NestedFrameAccessibility.Out C M H w ctx active datum psi
    (fun rho=>HoleMonotonicity.consList(NestedSubstitutionReading.readValues cval env phi hi rho ds)rho)
    (NestedHoleRelation.drop(d-hi)r)->
  NestedAccMotive.Conclusion C M H env model phi ctx w prog d term q r(readAt d term).
Proof.
  intros prog active d hi us ds ids term w reset hikey depth holedepth shape scopes absent psi params indices payload q r holes typed symmetric
    [A[small[invariant carrier]]].
  set(base:=fun(rho:nat->V)i=>rho(i+(d-hi))).
  set(parameters:=fun rho=>HoleMonotonicity.consList(NestedSubstitutionReading.readValues cval env phi hi(base rho)ds)(base rho)).
  set(indexValues:=fun rho=>map(interp cval env phi rho)(map(readAt d)ids)).
  assert(arguments:Forall(SourceFrame.Frame d)(ds++ids)).
  { pose proof(proj1 typed)as frame;rewrite shape in frame;exact(proj2(proj1(SourceSpines.frame _ _ _)frame)). }
  apply Forall_app in arguments as[parameter_frames index_frames].
  assert(values:forall rho,map(interp cval env phi rho)(map(readAt d)ds)=
    NestedSubstitutionReading.readValues cval env phi hi(base rho)ds).
  { intro rho;rewrite map_map;apply map_ext_in;intros a inside.
    apply NestedContextPrefix.value;[exact depth|exact(proj1(Forall_forall _ _)scopes a inside)|].
    exact(proj1(proj2(proj1(Forall_forall _ _)parameter_frames a inside))). }
  assert(closed:readAt d term=mkAppN(EConst(StoredLfpDatum.member datum m)us)(map(readAt d)ds++map(readAt d)ids)).
  { rewrite shape,SourceSpines.reading,map_app;reflexivity. }
  assert(reading:forall rho rho0,r rho rho0->
    P.mem C(TupleTowers.tupW C M(StoredLfpDatum.indexLevel datum m psi)(indexValues rho))
      (StoredLfpDatum.indices C M H datum psi(parameters rho)m)/\
    interp cval env phi rho(readAt d term)=
      P.app C M(StoredLfpDatum.carrier C M H datum psi(parameters rho)m)
        (TupleTowers.tupW C M(StoredLfpDatum.indexLevel datum m psi)(indexValues rho))).
  { intros rho rho0 related.
    destruct(SourceFramedReading.graded env model phi r d term typed rho rho0 related)as[[denoted type]rest].
    rewrite closed in denoted,type|-*.
    destruct(SourcePreservingContainerLeaf.reading C M H env cval datum clause signature m cv caps member lookup
      (@em_cval_congr V ST env model)identity phi us(map(readAt d)ds)(map(readAt d)ids)
      ltac:(rewrite length_map;exact params)ltac:(rewrite length_map;exact indices)rho(base rho)denoted type)
      as[_[_[_[index equal]]]].
    change(P.mem C(TupleTowers.tupW C M(StoredLfpDatum.indexLevel datum m psi)(indexValues rho))
      (StoredLfpDatum.indices C M H datum psi
        (HoleMonotonicity.consList(map(interp cval env phi rho)(map(readAt d)ds))(base rho))m))in index.
    change(interp cval env phi rho(mkAppN(EConst(StoredLfpDatum.member datum m)us)(map(readAt d)ds++map(readAt d)ids))=
      P.app C M(StoredLfpDatum.carrier C M H datum psi
        (HoleMonotonicity.consList(map(interp cval env phi rho)(map(readAt d)ds))(base rho))m)
        (TupleTowers.tupW C M(StoredLfpDatum.indexLevel datum m psi)(indexValues rho)))in equal.
    rewrite values in index,equal;exact(conj index equal). }
  assert(same_indices:forall rho rho',r rho rho'->indexValues rho=indexValues rho').
  { intros rho rho' related;unfold indexValues;rewrite!map_map;apply map_ext_in;intros a inside.
    apply(FlatPositivityAcc.accNoOccurrence_const C M H cval env phi ctx prog d q r a holes).
    - apply SourceFramedReading.scope;exact(proj1(Forall_forall _ _)index_frames a inside).
    - exact(absent a inside).
    - exact related. }
  split.
  - intros positive rho rho' related point.
    destruct(reading rho rho' related)as[index equal].
    pose proof(eq_ind _ (fun A=>P.mem C(P.pt C M)A)point _ equal)as point_carrier.
    assert(width:m<StoredLfpDatum.width datum)by(pose proof(StoredLfpDatum.members_first C M H datum cval clause);lia).
    assert(family:P.mem C(StoredLfpDatum.carrier C M H datum psi(parameters rho)m)
      (Families.famSpace C M(StoredLfpDatum.level datum psi)(StoredLfpDatum.indices C M H datum psi(parameters rho)m))).
    { apply(Tuples.lfpTuple_mem C M H);exact width. }
    pose proof(Families.famSpace_app C M H(StoredLfpDatum.level datum psi)
      (StoredLfpDatum.indices C M H datum psi(parameters rho)m)(StoredLfpDatum.carrier C M H datum psi(parameters rho)m)
      (TupleTowers.tupW C M(StoredLfpDatum.indexLevel datum m psi)(indexValues rho))family index)as strict.
    apply(Families.mem_strictU_pos C M H(StoredLfpDatum.level datum psi)_
      (fun zero=>positive(eq_trans(eq_sym payload)zero)))in strict.
    exfalso;exact(proj2(proj2 strict)point_carrier).
  - exists(fun rho=>A(base rho));split.
    + intros rho rho0 related x smallx belongs.
      destruct(reading rho rho0 related)as[index equal].
      pose proof(eq_ind _ (fun A=>P.mem C x A)belongs _ equal)as in_carrier.
      destruct(carrier(base rho)(base rho0)ltac:(exists rho,rho0;split;[exact related|auto])m member _ index x in_carrier)
        as[B[g[bounded[items keep]]]].
      exists B,(fun b=>NestedAccRestriction.raise(d-hi)(g b));split;[exact bounded|split].
      * intros b held;split.
        -- rewrite hikey.
           exact(NestedAccRestriction.raise_admissible ctx prog active d q r reset holedepth holes(g b)
             (proj1(items b held))).
        -- apply(proj1(NestedAccRestriction.holds C M H(d-hi)rho(g b)));exact(proj2(items b held)).
      * intros rho' rel held.
        destruct(reading rho' rho(symmetric rho rho' rel))as[index' equal'].
        refine(eq_ind_r(fun A=>P.mem C x A) _ equal').
        rewrite <-(same_indices rho rho' rel).
        apply(keep(base rho'));[exists rho,rho';split;[exact rel|auto]|].
        intros b belongsB;apply(proj2(NestedAccRestriction.holds C M H(d-hi)rho'(g b)));exact(held b belongsB).
    + split;[intro rho;apply small|].
      intros ignored missing rho rho' parameter_agree agreement;apply invariant.
      intros i[inside parameter];unfold base;apply parameter_agree;rewrite <-hikey in inside,parameter;lia.
Qed.
End Leaf.
End SourceNestedContainerAccess.
Print Assumptions SourceNestedContainerAccess.leaf.
