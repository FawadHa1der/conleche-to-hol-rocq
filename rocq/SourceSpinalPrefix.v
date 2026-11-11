(** An executed full argument chain fits the closed source declaration's
    raw parameter prefix. This preserves its individual domains without
    recovering them from equality of semantic Pi values. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SetTheory Syntax Denotes Semantics BlockParts BlockInstall
  OpenTyping SourceFrame SourceContext SourceClaims SourceConstants SourceIotaCertificates
  HoleMono SpineModel FittedSpine NullaryConstructorTyping CoreReduction CoreKnot
  SpinalInference SourceSpinalFit.
Import ListNotations.
Unset Implicit Arguments.
Module SourceSpinalPrefix.
Import BlockInstallation OpenTyping CoreReduction CoreKnot.
Section Fitting.
Context{V:Type}{ST:SetTheory V}.
Variables(env:Env)(model:EnvModel env)(phi:Name->nat)(mode:CheckMode)(fuel d:nat)
  (gamma:list Expr)(rho:nat->V).
Let cv:=em_cval model.
Let r:=pureKnot mode fuel.
Hypothesis infer_calls:forall e T,infer r env d e=ret T->SourceClaims.Full env model phi d e T.
Hypothesis defeq_calls:forall a b,defeq r env d a b=ret true->SourceClaims.DefEq env model phi d a b.
Hypothesis eager_calls:forall a b,defeqE r env d a b=ret true->SourceClaims.DefEq env model phi d a b.
Hypothesis sat:Sat cv env phi gamma rho.
Theorem fitted:forall args T out fs tail,SpinalInference.chain true r env d T args=ret out->
  hasFvar T=false->InductiveBlocks.stripPis(length args)T=Some(fs,tail)->
  SourceIotaCertificates.Good env model phi d gamma rho T->
  Forall(SourceIotaCertificates.Good env model phi d gamma rho)args->
  WellDenoted cv env phi rho T->
  HoleMonotonicity.SpineFit cv env phi rho fs(map(fun a=>interp cv env phi rho(readAt d a))args).
Proof.
  intros args T out fs tail run closed strip good arguments typed.
  assert(read:readAt d T=T)by(unfold readAt;apply closeN_of_no_fvar;exact closed).
  destruct(SourceSpinalFit.original env model phi mode fuel d gamma rho infer_calls defeq_calls eager_calls sat
    args T out run good arguments ltac:(rewrite read;exact typed)
    (NullaryConstructorTyping.arity _ _ _ _ strip))as[rest fitted].
  rewrite read in fitted;destruct(InductiveBlocks.stripPis_rebuild _ _ _ _ strip)as[count rebuilt].
  rewrite <-rebuilt in fitted.
  apply(FittedSpine.telefit cv env phi fs _ rho tail rest);[rewrite length_map;exact(eq_sym count)|exact fitted].
Qed.
End Fitting.
End SourceSpinalPrefix.
Print Assumptions SourceSpinalPrefix.fitted.
