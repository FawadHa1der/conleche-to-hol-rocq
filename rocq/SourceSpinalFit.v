(** The argument checks recovered from full source inference establish
    the raw telescope fit even for proof-valued applications. Ordinary
    and eager comparisons retain their actual executed dispatch. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SetTheory Syntax Denotes Semantics SpineModel BlockInstall
  OpenTyping SourceFrame SourceContext SourceClaims SourceCheckedTerm SourceIotaCertificates
  SourceIotaTeleFit CoreReduction CoreInference CoreKnot CoreRigid SpinalInference.
Import ListNotations.
Unset Implicit Arguments.
Module SourceSpinalFit.
Import BlockInstallation OpenTyping SourceFrame SourceContext CoreReduction CoreKnot.
Section Reading.
Context{V:Type}{ST:SetTheory V}.
Variables(env:Env)(model:EnvModel env)(phi:Name->nat)(mode:CheckMode)(fuel d:nat)
  (gamma:list Expr)(rho:nat->V).
Let cv:=em_cval model.
Let r:=pureKnot mode fuel.
Hypothesis infer_calls:forall e T,infer r env d e=ret T->SourceClaims.Full env model phi d e T.
Hypothesis defeq_calls:forall a b,defeq r env d a b=ret true->SourceClaims.DefEq env model phi d a b.
Hypothesis eager_calls:forall a b,defeqE r env d a b=ret true->SourceClaims.DefEq env model phi d a b.
Hypothesis sat:Sat cv env phi gamma rho.
Let Good:=SourceIotaCertificates.Good env model phi d gamma rho.
Lemma argument:forall a A,SpinalInference.checkArg true r env d a A=ret tt->
  Good a->Good A->GradedTy cv env phi rho(readAt d A)->
  WellDenoted cv env phi rho(readAt d a) /\
  interp cv env phi rho(readAt d a) ∈ˢ interp cv env phi rho(readAt d A).
Proof.
  intros a A run[hfa[hca hga]][hfA[hcA hgA]]typed.
  unfold SpinalInference.checkArg in run;apply bind_ok in run as[ta[hi run]].
  apply bind_ok in run as[ok[he accepted]];apply guard_ok in accepted as[okTrue _];subst ok.
  assert(equal:SourceClaims.DefEq env model phi d ta A).
  { unfold CoreInference.defeqArg in he;destruct(CoreInference.isEagerReduce a);
      [exact(eager_calls _ _ he)|exact(defeq_calls _ _ he)]. }
  exact(SourceCheckedTerm.claims env model phi d a ta A(infer_calls _ _ hi)equal
    hfa hfA gamma rho hca hcA sat hga hgA typed).
Qed.
Theorem fit:forall args T out,SpinalInference.chain true r env d T args=ret out->
  Good T->Forall Good args->WellDenoted cv env phi rho(readAt d T)->
  SpineModel.teleArity(length args)T=true->SourceIotaCertificates.Fit env model phi d rho T args.
Proof.
  induction args as[|a args ih];intros T out run good arguments typed arity;[constructor|].
  destruct T;try discriminate.
  inversion arguments as[|? ? good_a good_args];subst.
  cbn[SpinalInference.chain]in run;apply bind_ok in run as[next[step run]].
  unfold SpinalInference.step in step;apply bind_ok in step as[normal[normalized step]].
  pose proof(CoreRigid.whnf_forall mode fuel env d T1 T2 normal normalized)as equal;subst normal.
  apply bind_ok in step as[[][checked result]];inversion result;subst next.
  pose proof(SourceIotaCertificates.good_domain env model phi d gamma rho T1 T2 good)as domain.
  change(WellDenoted cv env phi rho(EForall(readAt d T1)(closeN d 1 T2)))in typed.
  destruct typed as[wdA[tyA[wdB tyB]]].
  destruct(argument a T1 checked good_a domain(conj wdA tyA))as[wd_a mem_a].
  constructor;[exact wd_a|exact mem_a|].
  apply(ih(instantiate1 T2 a 0)out run).
  - exact(SourceIotaCertificates.good_instantiate env model phi d gamma rho T1 T2 a good good_a).
  - exact good_args.
  - rewrite(SourceIotaCertificates.residual_reading env model phi d gamma rho T1 T2 a good good_a).
    apply(proj2(@WellDenoted_inst0 V ST cv env phi(closeN d 1 T2)(readAt d a)rho wd_a));exact(wdB _ mem_a).
  - apply SourceIotaTeleFit.arity_instantiate;exact arity.
Qed.
Theorem original:forall args T out,SpinalInference.chain true r env d T args=ret out->
  Good T->Forall Good args->WellDenoted cv env phi rho(readAt d T)->
  SpineModel.teleArity(length args)T=true->exists rest,
  SpineModel.TeleFit cv env phi rho(readAt d T)(map(fun a=>interp cv env phi rho(readAt d a))args)rest.
Proof.
  intros args T out run good arguments typed arity.
  apply(SourceIotaTeleFit.original env model phi d rho T args(fit args T out run good arguments typed arity)
    (proj1 good));[|exact arity].
  eapply Forall_impl;[|exact arguments];intros a ga;exact(proj1 ga).
Qed.
End Reading.
End SourceSpinalFit.
Print Assumptions SourceSpinalFit.original.
