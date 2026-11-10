(** Generated rule inference is sound in the exact temporary environment
    used by classRecsRulesOk. Its model uses the final graph assignments but
    keeps every new rule list empty, so the inference proof does not assume
    the new iota laws it is used to establish. The old environment services
    below are the persistent contracts already available before this batch. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SetTheory ProjectionPoint Syntax Semantics BlockParts BlockInstall BlockPositivity BlockRecursor BlockRecCheck
  CoreKnot CoreReduction EnvironmentGrowth SourceScopes CoreLiterals SourceClaims SourceKnot
  SourceProjectionFrames SourceProjectionTypes SourceProjectionFields SourceProjectionInvariant SourceTablePresence
  SourceActiveEta SourceUnitCertificate NatEquationInvariant NatWfInvariant SourceRecursorEvidence
  BareRecursorModel BareRecursorGrowth BareRecursorKnot CheckedRuleTyping SignatureReading BlockRecursorFacts.
Unset Implicit Arguments.
Module SourceBareRuleTyping.
Import BlockInstallation BlockRecursors GeneratedRecursorCheck CoreKnot CoreReduction.
Section Typing.
Context{V:Type}{ST:SetTheory V}{PP:@ProjectionPoint V ST}.
Variables(env:Env)(model:EnvModel env)(mode:CheckMode)(fuel:nat)
  (p:InductiveBlocks.BlockShape)(g:ClassGen)(k:nat)(rcs:list InductiveBlocks.RecShape)
  (incoming gens:list ConstantVal)(classes:list nat).
Local Abbreviation ops:=(checkerOps(pureKnot mode fuel)).
Local Abbreviation envR:=(classFeR p(genClasses g)gens classes env).
Variable out:list(ConstantVal*(TargetMajor*list Expr)).
Hypothesis types_run:classRecTysOk ops env g k rcs incoming classes=ret gens.
Hypothesis rules_run:classRecsRulesOk ops env envR g(classRecOf classes gens)gens classes=ret out.
Local Abbreviation env3:=(consBlockRecsT(Env_find env)p 0 out env).
Variable final:EnvModel env3.
Hypothesis growth:EnvironmentGrowth.Grows env(em_cval model)env3(em_cval final).
Definition bareModel:EnvModel envR:=BareRecursorModel.installed ops env envR g(classRecOf classes gens)gens classes out p rules_run final.
Lemma bare_growth:EnvironmentGrowth.Grows env(em_cval model)envR(em_cval bareModel).
Proof. exact(BareRecursorGrowth.installed _ _ _ _ _ _ _ _ _ rules_run model final growth). Qed.
Lemma same_values:em_cval bareModel=em_cval final.
Proof. reflexivity. Qed.
Hypothesis nat_capability:natLit_wf env->CoreLiterals.natLitSupported env=true.
Hypothesis scoped:SourceScopes.Scoped env.
Hypothesis structural:NatEquationInvariant.Certified env(em_cval model).
Hypothesis wf:NatWfInvariant.Certified env(em_cval model).
Hypothesis table_presence:SourceTablePresence.Holds env.
Hypothesis projection_scope:SourceProjectionFrames.Scoped env.
Hypothesis projection_names:SourceProjectionInvariant.ConstructorNames env.
Hypothesis projection_types:SourceProjectionTypes.Holds env(em_cval model).
Hypothesis projection_fields:SourceProjectionFields.Holds env(em_cval model).
Hypothesis eta:SourceActiveEta.Values env(em_cval model).
Hypothesis units:SourceUnitCertificate.UnitTypes env(em_cval model).
Hypothesis recursors:SourceRecursorEvidence.Holds env(em_cval model).
Theorem sound:forall phi nextmode nextfuel,verifiedChecks nextmode=true->
  SourceKnot.Sound envR bareModel phi(pureKnot nextmode nextfuel).
Proof.
  intros phi nextmode nextfuel hv.
  exact(BareRecursorKnot.sound env model ops p g k rcs incoming gens classes(genClasses g)
    types_run bareModel bare_growth nat_capability scoped structural wf table_presence projection_scope
    projection_names projection_types projection_fields eta units recursors phi nextmode nextfuel hv).
Qed.
Hypothesis verified:verifiedChecks mode=true.
Theorem infer:forall phi e ty,opInfer ops envR 0 e=ret ty->SourceClaims.Full envR bareModel phi 0 e ty.
Proof. intros phi e ty hr;exact(SourceKnot.infer_sound envR bareModel phi _ (sound phi mode fuel verified)0 e ty hr). Qed.
Theorem reading:forall phi envT cv n rhs,BlockRecursorFacts.RuleChecked ops envT envR cv n rhs->forall rho,
  WellDenoted(em_cval final)env3 phi rho rhs.
Proof.
  intros phi envT cv n rhs hr rho.
  exact(CheckedRuleTyping.reading envR env3 bareModel ops phi
    (BareRecursorModel.checked _ _ _ _ _ _ _ _ _ rules_run)(infer phi)envT cv n rhs hr rho).
Qed.
Theorem frozen:forall phi envT cv n rhs base,BlockRecursorFacts.RuleChecked ops envT envR cv n rhs->forall rho,
  WellDenoted(em_cval final)env3 phi rho rhs /\
  interp(em_cval final)env3 phi rho rhs=interp(em_cval final)env3 phi base rhs.
Proof.
  intros phi envT cv n rhs base hr rho.
  exact(CheckedRuleTyping.frozen envR env3 bareModel ops phi
    (BareRecursorModel.checked _ _ _ _ _ _ _ _ _ rules_run)(infer phi)envT cv n rhs base hr rho).
Qed.
End Typing.
End SourceBareRuleTyping.
Print Assumptions SourceBareRuleTyping.frozen.
