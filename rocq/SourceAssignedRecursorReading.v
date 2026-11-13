(** Exact expression readings of assigned generated recursors. This
    interface is supplied by a constructed model's entries theorem and
    does not constrain the elimination regime used to construct it. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SetTheory Syntax Denotes Semantics BlockParts BlockInstall BlockRecursor
  SourceModelExtension SpineModel.
Unset Implicit Arguments.
Module SourceAssignedRecursorReading.
Import BlockInstallation BlockRecursors.
Section Reading.
Context{V:Type}{ST:SetTheory V}.
Variables(envC:Env)(p:InductiveBlocks.BlockShape)(recs:list(ConstantVal*(TargetMajor*list Expr)))
  (value:(Name->nat)->nat->V).
Definition info c(entry:ConstantVal*(TargetMajor*list Expr)):=
  CIRec(fst entry)(InductiveBlocks.majorIdxAt p c)(InductiveBlocks.rulePrefixAt p c)
    (tgtStoredRules(Env_find envC)(fst entry)(InductiveBlocks.rulePrefixAt p c)(fst(snd entry))(snd(snd entry))).
Definition Holds env(cval:Name->(Name->nat)->V):=forall c entry,nth_error recs c=Some entry->
  Env_find env(cv_name(fst entry))=Some(info c entry) /\forall phi,cval(cv_name(fst entry))phi=value phi c.
Variables(env:Env)(model:EnvModel env).
Hypothesis assigned:Holds env(em_cval model).
Theorem constant:forall c cv major rhss,nth_error recs c=Some(cv,(major,rhss))->forall phi rho us,
  interp(em_cval model)env phi rho(EConst(cv_name cv)us)=value(Level_substFn phi(cv_lparams cv)us)c.
Proof.
  intros c cv major rhss row phi rho us.
  destruct(assigned c(cv,(major,rhss))row)as[found equal].
  cbn[fst snd]in found,equal;cbn[interp];rewrite found;cbn[info toConstantVal fst snd];exact(equal _).
Qed.
Theorem future_constant:forall next(nextModel:EnvModel next),
  SourceModelExtension.Holds env(em_cval model)next(em_cval nextModel)->
  forall c cv major rhss,nth_error recs c=Some(cv,(major,rhss))->forall phi rho us,
  interp(em_cval nextModel)next phi rho(EConst(cv_name cv)us)=value(Level_substFn phi(cv_lparams cv)us)c.
Proof.
  intros next nextModel extension c cv major rhss row phi rho us.
  destruct(assigned c(cv,(major,rhss))row)as[found equal];cbn[fst snd]in found,equal.
  pose proof(SourceModelExtension.lookup _ _ _ _ extension _ _ found)as lookup.
  cbn[interp];rewrite lookup;cbn[info toConstantVal fst snd].
  rewrite(SourceModelExtension.leaf _ _ _ _ extension _ _ found);exact(equal _).
Qed.
End Reading.
End SourceAssignedRecursorReading.
Print Assumptions SourceAssignedRecursorReading.future_constant.
