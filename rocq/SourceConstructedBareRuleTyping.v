(** Generated RHS typing over the actual accepted nested constructor
    result. The inference model has the final values and empty new rules;
    every old checker service is derived before the new iota law. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge ProjectionPoint Syntax Denotes Semantics
  BlockParts BlockInstall BlockPositivity BlockTail BlockRecursor BlockRecCheck BlockRecursorFacts
  CoreKnot CoreReduction NestedConstructorConstruction SourceSignedFoundation SourceRecursorWitness
  SourceConstructedMiddleServices EnvironmentGrowth SourceModelExtension SourceKnot SourceClaims
  BareRecursorModel BareRecursorGrowth BareRecursorKnot CheckedRuleTyping RecursorBatchFacts.
Import ListNotations.
Unset Implicit Arguments.
Module SourceConstructedBareRuleTyping.
Import BlockInstallation BlockPositivity BlockRecursors UniformBlockInstall GeneratedRecursorCheck.
Section Constructed.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(old:EnvModel env)(prior:SourceSignedFoundation.State C M H env old)
  (mode:CheckMode)(fuel sourceNp:nat)(decl:list ConstantInfo)(raw:InductiveBlocks.BlockShape)(q:BlockPass)(out:Env)
  (result:NestedConstructorConstruction.Result C M H env old mode fuel decl raw q out).
Hypothesis shape:InductiveBlocks.blockShape sourceNp decl=Some raw.
Hypothesis verified:verifiedChecks mode=true.
Local Abbreviation ctx:=(NestedConstructorConstruction.context C M H env old mode fuel decl raw q out result).
Local Abbreviation middle:=(NestedConstructorConstruction.middle C M H env old mode fuel decl raw q out result).
Local Abbreviation envC:=(InductiveBlocks.consBlockCtors(ctxNumParams ctx)(passCtors q)(passEnv q)).
Local Abbreviation ops:=(CoreKnot.opsAt mode fuel).
Variables(nested:bool)(block:list ConstantInfo)(recs:list(ConstantVal*(TargetMajor*list Expr)))
  (g:ClassGen)(pre:list Expr)(gens:list ConstantVal).
Hypothesis facts:SourceRecursorWitness.Facts ops envC(passShape q)nested(passParams q)(passTable q)
  (passReading q)(passClasses q)(passFormers q)block recs g pre gens.
Local Definition types:=SourceRecursorWitness.types _ _ _ _ _ _ _ _ _ _ _ _ _ _ facts.
Local Definition rules:=SourceRecursorWitness.rules _ _ _ _ _ _ _ _ _ _ _ _ _ _ facts.
Local Abbreviation envR:=(classFeR(passShape q)(genClasses g)gens(readClasses(passReading q))envC).
Local Abbreviation finalEnv:=(consBlockRecsT(Env_find envC)(passShape q)0 recs envC).
Variable final:EnvModel finalEnv.
Hypothesis growth:EnvironmentGrowth.Grows envC(em_cval middle)finalEnv(em_cval final).
Definition rhsModel:EnvModel envR:=BareRecursorModel.installed ops envC envR g(classRecOf(readClasses(passReading q))gens)
  gens(readClasses(passReading q))recs(passShape q)rules final.
Lemma rhs_growth:EnvironmentGrowth.Grows envC(em_cval middle)envR(em_cval rhsModel).
Proof. exact(BareRecursorGrowth.installed _ _ _ _ _ _ _ _ _ rules middle final growth). Qed.
Theorem sound:forall phi nextmode nextfuel,verifiedChecks nextmode=true->
  SourceKnot.Sound envR rhsModel phi(CoreKnot.pureKnot nextmode nextfuel).
Proof.
  intros phi nextmode nextfuel hv.
  apply(@BareRecursorKnot.sound V ST(@from_core V C M H)envC middle ops(passShape q)g
    (InductiveBlocks.blockK(passShape q))(InductiveBlocks.bs_recs(passShape q))
    (map InductiveBlocks.rs_cvR(InductiveBlocks.bs_recs(passShape q)))gens(readClasses(passReading q))(genClasses g)
    types rhsModel rhs_growth).
  - exact(SourceConstructedMiddleServices.nat_capability C M H env old prior mode fuel decl raw q out result).
  - exact(SourceConstructedMiddleServices.scoped C M H env old prior mode fuel decl raw q out result).
  - exact(SourceConstructedMiddleServices.structural C M H env old prior mode fuel decl raw q out result).
  - exact(SourceConstructedMiddleServices.wf C M H env old prior mode fuel decl raw q out result).
  - exact(SourceConstructedMiddleServices.presence C M H env old prior mode fuel decl raw q out result).
  - exact(SourceConstructedMiddleServices.projection_scope C M H env old prior mode fuel decl raw q out result).
  - exact(SourceConstructedMiddleServices.projection_names C M H env old prior mode fuel decl raw q out result).
  - exact(SourceConstructedMiddleServices.projection_types C M H env old prior mode fuel decl raw q out result).
  - exact(SourceConstructedMiddleServices.projection_fields C M H env old prior mode fuel decl raw q out result).
  - exact(SourceConstructedMiddleServices.eta C M H env old prior mode fuel sourceNp decl raw q out result shape).
  - exact(SourceConstructedMiddleServices.units C M H env old prior mode fuel sourceNp decl raw q out result shape).
  - exact(SourceConstructedMiddleServices.recursors C M H env old prior mode fuel decl raw q out result).
  - exact hv.
Qed.
Theorem infer:forall phi e ty,opInfer ops envR 0 e=ret ty->SourceClaims.Full envR rhsModel phi 0 e ty.
Proof. intros phi e ty run;exact(SourceKnot.infer_sound envR rhsModel phi _ (sound phi mode fuel verified)0 e ty run). Qed.
Theorem frozen:forall phi envT cv n rhs anchor,BlockRecursorFacts.RuleChecked ops envT envR cv n rhs->forall rho,
  WellDenoted(em_cval final)finalEnv phi rho rhs /\
  interp(em_cval final)finalEnv phi rho rhs=interp(em_cval final)finalEnv phi anchor rhs.
Proof.
  intros phi envT cv n rhs anchor checked rho.
  exact(CheckedRuleTyping.frozen envR finalEnv rhsModel ops phi
    (BareRecursorModel.checked _ _ _ _ _ _ _ _ _ rules)(infer phi)envT cv n rhs anchor checked rho).
Qed.
Lemma checked_rules:forall cv c ctors rhss,
  Forall2(BlockRecursorFacts.ConstructorRuleGenerated ops envC envR g(classRecOf(readClasses(passReading q))gens)cv c)ctors rhss->
  forall rhs,In rhs rhss->exists n,BlockRecursorFacts.RuleChecked ops envC envR cv n rhs.
Proof.
  intros cv c ctors rhss checked;induction checked;intros rhs inside;[contradiction|].
  destruct inside as[<-|inside].
  - exists(genNumParams g+length(genSlots g)+ctorNumFields x);exact(proj2 H0).
  - exact(IHchecked rhs inside).
Qed.
Theorem returned:forall c cv major rhss,nth_error recs c=Some(cv,(major,rhss))->
  forall j rhs,nth_error rhss j=Some rhs->forall phi anchor rho,
  WellDenoted(em_cval final)finalEnv phi rho rhs /\
  interp(em_cval final)finalEnv phi rho rhs=interp(em_cval final)finalEnv phi anchor rhs.
Proof.
  intros c cv major rhss row j rhs selected phi anchor rho.
  destruct(RecursorBatchFacts.rules_indexed _ _ _ _ _ _ _ _ rules c cv major rhss row)
    as[target[cvAt[targetAt[majorEq run]]]].
  destruct(checked_rules cv target _ rhss(BlockRecursorFacts.classRulesOk_generated _ _ _ _ _ _ _ _ _ run)
    rhs(nth_error_In _ _ selected))as[n checked].
  exact(frozen phi envC cv n rhs anchor checked rho).
Qed.
Theorem future_returned:forall next(nextModel:EnvModel next),
  SourceModelExtension.Holds finalEnv(em_cval final)next(em_cval nextModel)->
  forall c cv major rhss,nth_error recs c=Some(cv,(major,rhss))->
  forall j rhs,nth_error rhss j=Some rhs->forall phi anchor rho,
  WellDenoted(em_cval nextModel)next phi rho rhs /\
  interp(em_cval nextModel)next phi rho rhs=interp(em_cval final)finalEnv phi anchor rhs.
Proof.
  intros next nextModel extension c cv major rhss row j rhs selected phi anchor rho.
  destruct(returned c cv major rhss row j rhs selected phi anchor rho)as[denoted frozen].
  destruct(SourceModelExtension.denotation _ _ _ _ extension rhs phi rho denoted)as[equal future].
  split;[exact future|rewrite equal;exact frozen].
Qed.
End Constructed.
End SourceConstructedBareRuleTyping.
Print Assumptions SourceConstructedBareRuleTyping.returned.
Print Assumptions SourceConstructedBareRuleTyping.future_returned.
