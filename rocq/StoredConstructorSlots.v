(** A fitted recorded payload supplies graded application slots for the
    actual named constructor. Raw telescope typing comes from the current
    model and its installed constructor-reading companion. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  BlockParts BlockInstall BlockPositivity BlockHoleFacts FormerCheckFacts ConstructorGroupFacts OpenTyping OpenSyntaxFacts
  HoleMono SpineModel StoredLfpDatum StoredFormerSignature StoredFormerSyntax StoredFormerLevels
  StoredConstructorReading StoredConstructorRawFields SourceModelContext SourceModelExtension
  FittedSpine FittedParameterEquality SourceTelescopeExtension ContainerCtorLookup.
Import ListNotations.
Unset Implicit Arguments.
Module StoredConstructorSlots.
Import BlockInstallation BlockPositivity.
Section Slots.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(model:EnvModel env)(datum:StoredLfpDatum.Data V).
Local Abbreviation cval:=(em_cval model).
Hypothesis clause:StoredLfpDatum.Clause C M H datum cval.
Hypothesis signature:StoredFormerSignature.Holds C M H datum cval.
Hypothesis syntax:StoredFormerSyntax.Holds env cval datum.
Hypothesis levels:StoredFormerLevels.Holds env cval datum.
Hypothesis names:length(StoredLfpDatum.names datum)=StoredLfpDatum.members datum.
Theorem checked:forall c j cv np nf,StoredConstructorReading.Entry C M H datum env c j cv np nf->
  forall psi base ps fs,length ps=np->
  StoredLfpDatum.ParameterSat C M H datum psi(HoleMonotonicity.consList ps base)->
  HoleMonotonicity.SpineFit(StoredLfpDatum.frozenValues datum)(StoredLfpDatum.frozenEnv datum)psi
    (StoredLfpDatum.frame C M H datum psi(HoleMonotonicity.consList ps base)
      (StoredLfpDatum.carrier C M H datum psi(HoleMonotonicity.consList ps base)))
    (StoredLfpDatum.fields datum psi c j)fs->forall rho,
  SpineModel.Slots(interp cval env psi rho(EConst(cv_name cv)(map LParam(cv_lparams cv))))(ps++fs).
Proof.
  intros c j cv np nf entry psi base ps fs count satisfied payload rho.
  destruct(StoredConstructorRawFields.checked C M H env cval datum clause signature syntax levels names
    c j cv np nf entry psi base ps count satisfied)as[params[body[raw[leaf[paramStrip[fieldStrip fields]]]]]].
  assert(parameterSat:Sat cval env psi(rev params)(HoleMonotonicity.consList ps base)).
  { apply(SourceModelContext.satisfied _ _ _ _(StoredFormerSyntax.frozen env cval datum syntax)).
    pose proof(StoredConstructorReading.parameters C M H datum env c j cv np nf entry psi _ satisfied)as sat.
    unfold FormerCheckFacts.parameters in sat.
    rewrite(ConstructorGroupFacts.stripPis_piBinders _ _ _ _ paramStrip)in sat.
    rewrite <-(proj1(InductiveBlocks.stripPis_rebuild _ _ _ _ paramStrip)),firstn_app,firstn_all,Nat.sub_diag in sat.
    cbn[firstn]in sat;rewrite app_nil_r in sat;exact sat. }
  assert(parameterFit:HoleMonotonicity.SpineFit cval env psi base params ps).
  { apply FittedSpine.fixed;[rewrite(proj1(InductiveBlocks.stripPis_rebuild _ _ _ _ paramStrip));exact count|exact parameterSat]. }
  pose proof(StoredConstructorReading.lookup C M H datum env c j cv np nf entry)as lookup.
  pose proof(ContainerCtorLookup.found_name env _ _ lookup)as named;
    change(cv_name cv=StoredLfpDatum.constructorName datum c j)in named.
  assert(found:Env_find env(cv_name cv)=Some(CICtor cv np nf))by(rewrite named;exact lookup).
  assert(arity:length(map LParam(cv_lparams cv))=length(cv_lparams cv))by(apply length_map).
  destruct(@em_type_ok V ST env model _ _ found psi base _ arity)as[denoted[typed member]].
  assert(instance:instL(cv_lparams cv)(map LParam(cv_lparams cv))(cv_type cv)=cv_type cv).
  { rewrite <-(OpenSyntaxFacts.instantiateLevels_defined _ _ _ (eq_sym arity)
      (StoredConstructorReading.declared C M H datum env c j cv np nf entry)).
    apply BlockHoleFacts.instantiateLevels_identity. }
  change(WellDenoted cval env psi base(instL(cv_lparams cv)(map LParam(cv_lparams cv))(cv_type cv)))in denoted.
  change(interp cval env psi base(EConst(cv_name cv)(map LParam(cv_lparams cv))) ∈ˢ
    interp cval env psi base(instL(cv_lparams cv)(map LParam(cv_lparams cv))(cv_type cv)))in member.
  rewrite instance in denoted,member.
  set(rest:=interp cval env psi(HoleMonotonicity.consList fs(HoleMonotonicity.consList ps base))leaf).
  assert(tele:SpineModel.TeleFit cval env psi base(cv_type cv)(ps++fs)rest).
  { apply(SourceTelescopeExtension.prefix cval env psi np(cv_type cv)params body paramStrip base ps fs rest parameterFit).
    apply(FittedParameterEquality.fit_telescope cval env psi nf body raw leaf fieldStrip _ fs).
    apply fields;exact payload. }
  exact(proj1(@SpineModel.slots_of_fit V ST cval env psi _ _ _ _ _ tele denoted member)).
Qed.
End Slots.
End StoredConstructorSlots.
Print Assumptions StoredConstructorSlots.checked.
