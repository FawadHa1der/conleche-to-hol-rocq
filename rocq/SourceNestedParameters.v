(** Executed inference supplies both parameter satisfaction and denotation
    of the actual parameter expressions at a reached source context. This
    uses full inference, including proof-valued applications; no non-point
    premise or semantic parameter-fit oracle is introduced. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  BlockInstall OpenTyping SourceFrame SourceContext SourceClaims SourceReduction
  SourceVariableBindings SourceBindingContext SourceIotaCertificates SpineModel
  CoreReduction CoreKnot HoleMono StoredLfpDatum StoredFormerSignature StoredFormerSyntax
  SourceStoredParameters LevelCompare.
Import ListNotations.
Unset Implicit Arguments.
Module SourceNestedParameters.
Import BlockInstallation OpenTyping SourceFrame SourceContext SourceVariableBindings CoreReduction CoreKnot.
Lemma apps_frame:forall args d f,Frame d f->Forall(Frame d)args->Frame d(mkAppN f args).
Proof.
  induction args as[|a args ih];intros d f head fields;[exact head|].
  inversion fields;subst;apply ih;[apply SourceReduction.frame_app;auto|assumption].
Qed.
Lemma apps_known:forall args vars f,Known vars f->Forall(Known vars)args->Known vars(mkAppN f args).
Proof.
  induction args as[|a args ih];intros vars f head fields;[exact head|].
  inversion fields;subst;apply ih;[apply known_app;auto|assumption].
Qed.
Lemma read_apps:forall args d f,readAt d(mkAppN f args)=mkAppN(readAt d f)(map(readAt d)args).
Proof. induction args as[|a args ih];intros d f;[reflexivity|cbn[mkAppN map];rewrite ih;reflexivity]. Qed.
Section Arguments.
Context{V:Type}{ST:SetTheory V}.
Variables(env:Env)(model:EnvModel env)(phi:Name->nat)(vars:list Expr)(rho:nat->V).
Local Abbreviation cval:=(em_cval model).
Hypothesis sat:Sat cval env phi(ContextOf vars)rho.
Theorem good:forall a,Frame(length vars)a->Known vars a->
  SourceIotaCertificates.Good env model phi(length vars)(ContextOf vars)rho a.
Proof.
  intros a frame known;split;[exact frame|].
  destruct(SourceBindingContext.context cval env phi(length vars)(ContextOf vars)a
    (context_length vars)frame(exact_bindings vars a known))as[context leaves].
  exact(conj context(leaves rho sat)).
Qed.
Theorem arguments:forall name us args out,
  Forall(Frame(length vars))args->Forall(Known vars)args->
  SourceClaims.Full env model phi(length vars)(mkAppN(EConst name us)args)out->
  Forall(fun a=>WellDenoted cval env phi rho(readAt(length vars)a))args.
Proof.
  intros name us args out frames known inferred.
  assert(head_frame:Frame(length vars)(EConst name us)).
  { split;[reflexivity|split;[reflexivity|intros leaf member;contradiction]]. }
  assert(head_known:Known vars(EConst name us))by(intros i ty member;contradiction).
  pose proof(apps_frame args _ _ head_frame frames)as frame.
  destruct(good _ frame(apps_known args _ _ head_known known))as[_[context leaves]].
  destruct(inferred frame)as[_[_ reading]].
  pose proof(proj1(reading(ContextOf vars)rho context sat leaves))as denoted.
  rewrite read_apps in denoted.
  destruct(SpineModel.wellDenoted_spine_inv cval env phi _ _ _ denoted)as[_[fields _]].
  rewrite Forall_map in fields;exact fields.
Qed.
End Arguments.
Section Parameters.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(model:EnvModel env)(phi:Name->nat)(mode:CheckMode)(vars:list Expr)(rho:nat->V).
Local Abbreviation cval:=(em_cval model).
Hypothesis infer_calls:forall fuel e T,infer(pureKnot mode fuel)env(length vars)e=ret T->SourceClaims.Full env model phi(length vars)e T.
Hypothesis defeq_calls:forall fuel a b,defeq(pureKnot mode fuel)env(length vars)a b=ret true->SourceClaims.DefEq env model phi(length vars)a b.
Hypothesis eager_calls:forall fuel a b,defeqE(pureKnot mode fuel)env(length vars)a b=ret true->SourceClaims.DefEq env model phi(length vars)a b.
Variables(datum:StoredLfpDatum.Data V).
Hypothesis clause:StoredLfpDatum.Clause C M H datum cval.
Hypothesis signature:StoredFormerSignature.Holds C M H datum cval.
Hypothesis syntax:StoredFormerSyntax.Holds env cval datum.
Theorem checked:forall member cv caps us args fuel out,
  member<StoredLfpDatum.members datum->Env_find env(StoredLfpDatum.member datum member)=Some(CIInd cv caps)->
  (forall psi,length args=length(StoredLfpDatum.params datum psi))->
  Sat cval env phi(ContextOf vars)rho->Forall(Frame(length vars))args->Forall(Known vars)args->
  infer(pureKnot mode fuel)env(length vars)(mkAppN(EConst(StoredLfpDatum.member datum member)us)args)=ret out->
  length us=length(cv_lparams cv)/\
  StoredLfpDatum.ParameterSat C M H datum(UniverseCompare.substFn phi(cv_lparams cv)us)
    (HoleMonotonicity.consList(map(fun a=>interp cval env phi rho(readAt(length vars)a))args)rho)/\
  Forall(fun a=>WellDenoted cval env phi rho(readAt(length vars)a))args.
Proof.
  intros member cv caps us args fuel out bound found count sat frames known run.
  assert(goods:Forall(SourceIotaCertificates.Good env model phi(length vars)(ContextOf vars)rho)args).
  { apply Forall_forall;intros a belongs;apply(good env model phi vars rho sat a);
      [exact(proj1(Forall_forall _ _)frames a belongs)|exact(proj1(Forall_forall _ _)known a belongs)]. }
  destruct(SourceStoredParameters.preserving C M H env model phi mode(length vars)(ContextOf vars)rho
    infer_calls defeq_calls eager_calls datum clause signature syntax member cv caps us args fuel out
    bound found count(context_length vars)sat goods run)as[arity fitted].
  split;[exact arity|split;[exact fitted|]].
  exact(arguments env model phi vars rho sat _ us args out frames known(infer_calls _ _ _ run)).
Qed.
End Parameters.
End SourceNestedParameters.
Print Assumptions SourceNestedParameters.checked.
