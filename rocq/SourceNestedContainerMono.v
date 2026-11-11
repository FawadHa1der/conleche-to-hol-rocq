(** The ContLeaf step at the actual nested-key scope. The source head is
    interpreted at its preserving valuation using constructed named
    identity; parameter values are transported from the current context
    to the reached prefix. Index arguments use their executed no-hole
    guards, while the carrier order comes from the frame induction. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  Family BlockInstall BlockPositivity OpenTyping HoleMono FlatPosMono SourceFrame
  ParameterContextBridge SourceFramedReading SourceSpines NestedContextPrefix
  NestedSubstitutionReading NestedHoleRelation StoredLfpDatum StoredFormerSignature
  SourcePreservingContainerLeaf LevelCompare.
Import ListNotations.
Unset Implicit Arguments.
Module SourceNestedContainerMono.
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
Theorem leaf:forall prog d hi us ds ids w,
  hi<=d->w=mkAppN(EConst(StoredLfpDatum.member datum m)us)(ds++ids)->
  Forall(SourceFrame.WScoped hi)ds->
  (forall a,In a ids->nestOcc(ctxNames ctx)(ctxNumParams ctx)(hiAt ctx(length prog))a=false)->
  let psi:=UniverseCompare.substFn phi(cv_lparams cv)us in
  length ds=length(StoredLfpDatum.params datum psi)->length ids=length(StoredLfpDatum.indexFields datum m psi)->
  forall r,FlatPositivityMono.HoleFrame ctx prog d r->SourceFramedReading.On env model phi r d w->
  (forall a b,NestedHoleRelation.drop(d-hi)r a b->
    Families.FamLe C M(StoredLfpDatum.indices C M H datum psi
      (HoleMonotonicity.consList(NestedSubstitutionReading.readValues cval env phi hi a ds)a)m)
      (StoredLfpDatum.carrier C M H datum psi(HoleMonotonicity.consList(NestedSubstitutionReading.readValues cval env phi hi a ds)a)m)
      (StoredLfpDatum.carrier C M H datum psi(HoleMonotonicity.consList(NestedSubstitutionReading.readValues cval env phi hi b ds)b)m))->
  HoleMonotonicity.MonoOn cval env phi r(readAt d w).
Proof.
  intros prog d hi us ds ids w depth shape scopes absent psi params indices r holes typed carrier.
  assert(arguments:Forall(SourceFrame.Frame d)(ds++ids)).
  { pose proof(proj1 typed)as frame;rewrite shape in frame;exact(proj2(proj1(SourceSpines.frame _ _ _)frame)). }
  apply Forall_app in arguments as[parameter_frames index_frames].
  assert(values:forall rho,
    map(interp cval env phi rho)(map(readAt d)ds)=
    NestedSubstitutionReading.readValues cval env phi hi(fun i=>rho(i+(d-hi)))ds).
  { intro rho;rewrite map_map;apply map_ext_in;intros a inside.
    apply NestedContextPrefix.value;[exact depth|exact(proj1(Forall_forall _ _)scopes a inside)|].
    exact(proj1(proj2(proj1(Forall_forall _ _)parameter_frames a inside))). }
  assert(reading:readAt d w=mkAppN(EConst(StoredLfpDatum.member datum m)us)(map(readAt d)ds++map(readAt d)ids)).
  { rewrite shape,SourceSpines.reading,map_app;reflexivity. }
  rewrite reading;apply(SourcePreservingContainerLeaf.mono C M H env cval datum clause signature m cv caps member lookup
    (@em_cval_congr V ST env model)identity phi us(map(readAt d)ds)(map(readAt d)ids)
    ltac:(rewrite length_map;exact params)ltac:(rewrite length_map;exact indices)
    r(fun rho i=>rho(i+(d-hi)))).
  - intros rho rho' related;destruct(SourceFramedReading.graded env model phi r d w typed rho rho' related)as[[denoted type][denoted' type']].
    rewrite reading in denoted,type,denoted',type';exact(conj denoted(conj type(conj denoted' type'))).
  - apply Forall_forall;intros e inside;apply in_map_iff in inside as[a[<- inside]].
    apply(FlatPositivityMono.noOccurrence_const cval env phi ctx prog d r a holes).
    + apply SourceFramedReading.scope;exact(proj1(Forall_forall _ _)index_frames a inside).
    + exact(absent a inside).
  - intros rho rho' related.
    change(Families.FamLe C M(StoredLfpDatum.indices C M H datum psi
      (HoleMonotonicity.consList(map(interp cval env phi rho)(map(readAt d)ds))(fun i=>rho(i+(d-hi))))m)
      (StoredLfpDatum.carrier C M H datum psi(HoleMonotonicity.consList(map(interp cval env phi rho)(map(readAt d)ds))(fun i=>rho(i+(d-hi))))m)
      (StoredLfpDatum.carrier C M H datum psi(HoleMonotonicity.consList(map(interp cval env phi rho')(map(readAt d)ds))(fun i=>rho'(i+(d-hi))))m)).
    rewrite!values.
    apply carrier;exists rho,rho';split;[exact related|split;reflexivity].
Qed.
End Leaf.
End SourceNestedContainerMono.
Print Assumptions SourceNestedContainerMono.leaf.
