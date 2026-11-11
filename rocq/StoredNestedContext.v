(** Satisfaction of the actual reached nested group's annotations.
    Candidate values are inserted in source group order; the stored
    constructor metadata supplies common levels and parameter counts. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics LevelCompare
  BlockInstall BlockPositivity OpenTyping FlatPosMono HoleMono Tuple SourceFrame SourceContext SourceVariableBindings
  SourceHoleSatisfaction NestedPosDeriv NestedIndexSyntax NestedGroupValuation NestedSubstitutionReading
  StoredLfpDatum StoredFormerSignature StoredFormerSyntax StoredConstructorReading StoredContainerGroup
  StoredGroupCoordinates StoredGroupValues StoredNestedHole.
Import ListNotations.
Unset Implicit Arguments.
Module StoredNestedContext.
Import BlockInstallation BlockPositivity OpenTyping.
Lemma holes_length:forall hi grp,length(NestedPositivity.grpHoles hi grp)=length grp.
Proof. intros;unfold NestedPositivity.grpHoles,mapIdx;rewrite length_map,length_combine,length_seq;lia. Qed.
Section Contexts.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(cval:Name->(Name->nat)->V)(ctx:NestCtx)(datum:StoredLfpDatum.Data V).
Hypothesis clause:StoredLfpDatum.Clause C M H datum cval.
Hypothesis signature:StoredFormerSignature.Holds C M H datum cval.
Hypothesis syntax:StoredFormerSyntax.Holds env cval datum.
Hypothesis readings:StoredConstructorReading.Holds C M H datum env.
Hypothesis lookup:forall n,ctxFind ctx n=Env_find env n.
Theorem row:forall hi us ds grp c k cv np nf,
  StoredContainerGroup.Facts ctx datum hi us ds grp->
  StoredConstructorReading.Entry C M H datum env c k cv np nf->length ds=np->
  Forall(SourceFrame.Frame hi)ds->forall phi rho base X,
  (forall a,In a ds->WellDenoted cval env phi rho(readAt hi a))->
  let psi:=UniverseCompare.substFn phi(cv_lparams cv)us in
  let ps:=NestedSubstitutionReading.readValues cval env phi hi rho ds in
  let params:=HoleMonotonicity.consList ps base in
  StoredLfpDatum.ParameterSat C M H datum psi params->
  Tuples.InTupleSpace C M(StoredLfpDatum.level datum psi)(StoredLfpDatum.width datum)
    (StoredLfpDatum.indices C M H datum psi params)X->forall j p,nth_error grp j=Some p->
  SourceFrame.Frame hi(snd p)/\FlatPositivityMono.TypeAt cval env phi rho hi(snd p)/\
  P.mem C(nth j(StoredGroupValues.values C M H datum psi grp params X)(P.pt C M))
    (interp cval env phi rho(readAt hi(snd p))).
Proof.
  intros hi us ds grp c k cv np nf group stored count frames phi rho base X arguments psi ps params sat candidate j p found.
  destruct(StoredGroupCoordinates.selected V ctx datum hi us ds grp
    (StoredConstructorReading.names C M H datum env readings)group j p found)as[_[bound name]].
  destruct(StoredConstructorReading.common_levels C M H datum env c k cv np nf stored _ bound)
    as[member[info[entry levels]]].
  destruct(StoredContainerGroup.instantiated _ _ _ _ _ _ group p(nth_error_In grp j found))as[ni run].
  destruct(NestedIndexSyntax.checked ctx hi(mkNestKey(fst p)us ds)ni(snd p)run)
    as[member'[info'[s[entry'[arity[strip[instantiate rest]]]]]]].
  cbn[keyName keyLevels keyArgs]in entry',arity,strip,instantiate.
  rewrite lookup,<-name,entry in entry';inversion entry';subst member' info'.
  destruct(StoredConstructorReading.canonical C M H datum env c k cv np nf stored)as[crest[canon[free sizes]]].
  assert(param_count:length ds=length(StoredLfpDatum.params datum psi))by(rewrite(proj1(sizes psi));exact count).
  pose proof(StoredNestedHole.specialized C M H env cval datum clause signature syntax
    _ member info us ds(snd p)hi phi rho base X bound entry instantiate frames arguments)as typed.
  rewrite levels in typed;fold psi ps params in typed.
  destruct(typed param_count sat candidate)as[frame[type value]].
  split;[exact frame|split;[exact type|]].
  rewrite(nth_error_nth _ _ (P.pt C M)(StoredGroupValues.selected C M H datum psi grp params X j p found));exact value.
Qed.
Theorem satisfied:forall vars us ds grp c k cv np nf,
  StoredContainerGroup.Facts ctx datum(length vars)us ds grp->
  StoredConstructorReading.Entry C M H datum env c k cv np nf->length ds=np->
  Forall(SourceFrame.Frame(length vars))ds->forall phi rho base X,
  Sat cval env phi(SourceVariableBindings.ContextOf vars)rho->
  (forall a,In a ds->WellDenoted cval env phi rho(readAt(length vars)a))->
  let psi:=UniverseCompare.substFn phi(cv_lparams cv)us in
  let ps:=NestedSubstitutionReading.readValues cval env phi(length vars)rho ds in
  let params:=HoleMonotonicity.consList ps base in
  StoredLfpDatum.ParameterSat C M H datum psi params->
  Tuples.InTupleSpace C M(StoredLfpDatum.level datum psi)(StoredLfpDatum.width datum)
    (StoredLfpDatum.indices C M H datum psi params)X->
  Sat cval env phi(SourceVariableBindings.ContextOf(vars++NestedPositivity.grpHoles(length vars)grp))
    (HoleMonotonicity.consList(StoredGroupValues.values C M H datum psi grp params X)rho).
Proof.
  intros vars us ds grp c k cv np nf group stored count frames phi rho base X old arguments psi ps params sat candidate.
  apply SourceHoleSatisfaction.append;[rewrite StoredGroupValues.length_values,holes_length;reflexivity|exact old|].
  intros j h found.
  assert(bound:j<length grp)by(rewrite <-holes_length with(hi:=length vars);apply nth_error_Some;rewrite found;discriminate).
  destruct(nth_error grp j)as[p|]eqn:entry;[|apply nth_error_None in entry;lia].
  rewrite(NestedGroupValuation.hole_at(length vars)grp j p entry)in found;inversion found;subst h.
  exists(snd p);split;[reflexivity|].
  exact(row(length vars)us ds grp c k cv np nf group stored count frames phi rho base X arguments sat candidate j p entry).
Qed.
End Contexts.
End StoredNestedContext.
Print Assumptions StoredNestedContext.satisfied.
