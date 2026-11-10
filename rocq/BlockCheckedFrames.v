(** Stored syntax required by actual cached block stages follows from
    the source's executed former and constructor declaration checks. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax BlockParts BlockInstall SourceFrame SourceConstants SourceDeclaration
  FormerCheckFacts InductiveStageScopes NestStoredConstructors.
Import ListNotations.
Unset Implicit Arguments.
Module BlockCheckedFrames.
Import BlockInstallation SourceFrame.
Theorem formers:forall ops env raw rec env1 cvs p,
  checkBlockInds ops env raw rec=ret(env1,(cvs,p))->Forall NestStoredConstructors.Closed cvs.
Proof.
  intros ops env raw rec env1 cvs p hr;apply Forall_forall;intros cv hc;apply In_nth_error in hc as[j hj].
  destruct(proj2(proj2(proj2(FormerCheckFacts.checkBlockInds_items _ _ _ _ _ _ _ hr)))j cv hj)as[ms[hm[ht hu]]].
  exact(proj2(SourceDeclaration.checked_scope _ _ _(proj1(proj2(proj2(checkBlockTele_shape _ _ _ _ _ _ ht)))))).
Qed.
Theorem members:forall (members:list InductiveBlocks.MemberShape) cvs,Forall NestStoredConstructors.Closed cvs->
  Forall(fun q=>Frame 0(cv_type(snd q)))(combine members cvs).
Proof.
  intros members;induction members;intros[|cv cvs]hc;cbn[combine];try constructor.
  - inversion hc as[|v rest[hfree hbound]ht];subst;apply SourceConstants.closed_frame;assumption.
  - inversion hc;subst;apply IHmembers;assumption.
Qed.
Theorem constructors:forall ops env0 env p members css sorts,
  checkBlockCtors ops env0 env p members=ret(css,sorts)->
  Forall(Forall(fun ca=>NestStoredConstructors.Closed(fst ca)))css.
Proof.
  intros;pose proof(InductiveStageScopes.checked_constructors _ _ _ _ _ _ _ H)as h.
  eapply Forall_impl;[|exact h];intros cs hc;eapply Forall_impl;[|exact hc];intros ca hca;exact(proj2 hca).
Qed.
End BlockCheckedFrames.
Print Assumptions BlockCheckedFrames.constructors.
