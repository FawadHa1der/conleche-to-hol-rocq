(** Fast indexed proposition rejection/acceptance, followed only when
    unknown by the actual cached two-stage proof-irrelevance query. *)
From Stdlib Require Import Bool.Bool.
From ConLeche Require Import Syntax BlockInstall SourceIndex CoreReduction CoreCertificates CoreKnot
  SourceFrame CachedState CachedInvariant CachedCoreCalls CachedFramedCalls CachedPropRead CachedProofIrrelevance.
Unset Implicit Arguments.
Module CachedPropositionCertificate.
Import BlockInstallation SourceFrame CachedState CachedInvariant.
Definition propI r fe d a b:CheckCM bool:=
  if CachedPropRead.notProofFast fe a||CachedPropRead.notProofFast fe b then retC false else
  if CachedPropRead.isProofFast fe a&&CachedPropRead.isProofFast fe b then retC true else
  CachedProofIrrelevance.proofIrrelI r d a b.
Theorem simulation:forall mode env fe r,
  (forall n,SourceIndex.find fe n=Env_find env n) ->
  (forall n,SourceIndex.findTable fe n=Env_findTable env n) ->
  CachedFramedCalls.Related mode env r ->forall s d a b v out,
  CSOK mode env s ->Frame d a ->Frame d b ->propI r fe d a b s=ret(v,out) ->
  CSOK mode env out /\exists fuel,CoreCertificates.propIrrel(CoreKnot.pureKnot mode fuel)env d a b=ret v.
Proof.
  intros mode env fe r lookup tables calls s d a b v out hs ha hb hr.
  unfold propI in hr;unfold CoreCertificates.propIrrel.
  destruct(CachedPropRead.fast_queries fe env lookup tables a)as[hna hpa].
  destruct(CachedPropRead.fast_queries fe env lookup tables b)as[hnb hpb].
  rewrite hna,hnb,hpa,hpb in hr.
  destruct(PropRead.PropRead.notProofFast env a||PropRead.PropRead.notProofFast env b);
    [inversion hr;subst;split;[exact hs|exists 0;reflexivity]|].
  destruct(PropRead.PropRead.isProofFast env a&&PropRead.PropRead.isProofFast env b);
    [inversion hr;subst;split;[exact hs|exists 0;reflexivity]|].
  eapply CachedProofIrrelevance.simulation;[exact calls|exact hs|exact ha|exact hb|exact hr].
Qed.
End CachedPropositionCertificate.
Print Assumptions CachedPropositionCertificate.simulation.
