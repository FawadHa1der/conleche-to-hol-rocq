(** Persistent, entry-specific runtime evidence for installed recursors.
    The future-environment quantifier permits new constants and projection
    tables, while preserving the stored entry and every old readable value.
    Ordinary, singleton, K and nested recursors may establish this same
    interface by different value-level proofs. In particular, this interface
    does not assert that a nonpoint result has a nonpoint major argument.

    This is an installation invariant, not a new set-theoretic primitive or
    an axiom of checker acceptance. Every newly installed entry must receive
    its evidence from the corresponding constructed value and rule proof. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SetTheory Syntax Denotes Semantics BlockInstall
  CoreReduction CoreKnot MajorPreparation IotaRunFacts SourceClaims SourceKnot
  SourceModelExtension SourceEmptyIota.
Import ListNotations.
Unset Implicit Arguments.
Module SourceRecursorEvidence.
Import BlockInstallation CoreReduction CoreKnot.
Section Evidence.
Context {V:Type}{ST:SetTheory V}.
Definition At (env:Env)(cval:Name->(Name->nat)->V)
  (name:Name)(cv:ConstantVal)(mi rp:nat)(rules:list RecRule):Prop :=
  forall next (model:EnvModel next),
    SourceModelExtension.Holds env cval next(em_cval model) ->
    Env_find next name=Some(CIRec cv mi rp rules) ->
    forall phi fuel mode, verifiedChecks mode=true ->
    (forall k mode', k<=fuel -> verifiedChecks mode'=true ->
      SourceKnot.Sound next model phi(pureKnot mode' k)) ->
    forall d e us reduct, getAppFn e=EConst name us ->
      MajorPreparation.runIota mode(majorCalls(pureKnot mode fuel))next d e=ret(Some reduct) ->
      SourceClaims.Red next model phi d e reduct.
Definition Holds (env:Env)(cval:Name->(Name->nat)->V):Prop :=
  forall name cv mi rp rules, Env_find env name=Some(CIRec cv mi rp rules) ->
    At env cval name cv mi rp rules.
Lemma at_extension : forall env cval next nextval,
  SourceModelExtension.Holds env cval next nextval ->
  forall name cv mi rp rules, At env cval name cv mi rp rules ->
    At next nextval name cv mi rp rules.
Proof.
  intros env cval next nextval he name cv mi rp rules law out model ho hf phi fuel mode hm lower d e us reduct hh hr.
  exact(law out model(SourceModelExtension.trans env cval next nextval out(em_cval model)he ho)
    hf phi fuel mode hm lower d e us reduct hh hr).
Qed.
Lemma empty : forall env cval name cv mi rp, At env cval name cv mi rp [].
Proof.
  intros env cval name cv mi rp next model he hf phi fuel mode hm lower d e us reduct hh hr.
  exfalso;exact(SourceEmptyIota.no_run next name cv mi rp mode(majorCalls(pureKnot mode fuel))d e us reduct hf hh hr).
Qed.
(** All old entries transport automatically. Only entries absent from the
    earlier environment require a new constructed runtime proof. *)
Theorem extend : forall env cval next nextval,
  SourceModelExtension.Holds env cval next nextval -> Holds env cval ->
  (forall name cv mi rp rules,Env_find env name=None ->
    Env_find next name=Some(CIRec cv mi rp rules) -> At next nextval name cv mi rp rules) ->
  Holds next nextval.
Proof.
  intros env cval next nextval he old fresh name cv mi rp rules hf.
  destruct(Env_find env name)as[entry|]eqn:ho.
  - pose proof(SourceModelExtension.lookup env cval next nextval he name entry ho)as hn.
    rewrite hf in hn;inversion hn;subst entry.
    exact(at_extension env cval next nextval he name cv mi rp rules(old name cv mi rp rules ho)).
  - exact(fresh name cv mi rp rules ho hf).
Qed.
Theorem reduction : forall env(model:EnvModel env),Holds env(em_cval model) ->
  forall phi fuel mode,verifiedChecks mode=true ->
  (forall k mode',k<=fuel ->verifiedChecks mode'=true ->SourceKnot.Sound env model phi(pureKnot mode' k)) ->
  forall d e reduct,MajorPreparation.runIota mode(majorCalls(pureKnot mode fuel))env d e=ret(Some reduct) ->
    SourceClaims.Red env model phi d e reduct.
Proof.
  intros env model evidence phi fuel mode hm lower d e reduct hr.
  destruct(IotaRunFacts.iota_success mode(MajorPreparation.fullOps(majorCalls(pureKnot mode fuel)))
    (MajorPreparation.prepareMajor mode(majorCalls(pureKnot mode fuel)))env d e reduct hr)
    as(name&us&cv&mi&rp&rules&prepared&hh&hf&rest).
  exact(evidence name cv mi rp rules hf env model(SourceModelExtension.refl env(em_cval model))
    hf phi fuel mode hm lower d e us reduct hh hr).
Qed.
End Evidence.
End SourceRecursorEvidence.
Print Assumptions SourceRecursorEvidence.extend.
Print Assumptions SourceRecursorEvidence.reduction.
