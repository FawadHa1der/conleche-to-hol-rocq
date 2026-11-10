(** The actual block context opens canonical parameters from a checked,
    closed former. Their exact count and hereditary frames need no model. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax BlockParts BlockInstall BlockPositivity OpenSyntaxFacts
  SourceFrame SourceOpenBindings HoleBindingSyntax NestStoredConstructors.
Import ListNotations.
Unset Implicit Arguments.
Module BlockParameterFrames.
Import BlockInstallation BlockPositivity SourceFrame.
Theorem parameters:forall p cvs find ctx holes,Forall NestStoredConstructors.Closed cvs->
  blockNestCtx p cvs find=ret(ctx,holes)->
  Forall(Frame(InductiveBlocks.bs_nP p))(ctxParams ctx)/\length(ctxParams ctx)=InductiveBlocks.bs_nP p.
Proof.
  intros p cvs find ctx holes hc hr;unfold blockNestCtx in hr.
  apply bind_ok in hr as[cv[hcv hr]];apply unwrap_ok in hcv.
  apply bind_ok in hr as[[ps tail][hp hr]];apply unwrap_ok in hp.
  apply bind_ok in hr as[hs[hh hr]];inversion hr;subst ctx holes;cbn[ctxParams fst snd].
  assert(hin:In cv cvs)by(destruct cvs;cbn[hd_error]in hcv;[discriminate|inversion hcv;left;reflexivity]).
  destruct(proj1(Forall_forall _ _)hc cv hin)as[hfree hbound].
  pose proof(proj1(SourceOpenBindings.closed _ _ _ _ hfree hbound hp))as hb.
  pose proof(proj1(OpenSyntaxFacts.openPisAtFvars_vars _ _ _ _ _ hp))as hlen.
  split;[rewrite <-hlen;apply Forall_forall;intros e he;exact(HoleBindingSyntax.frame_member ps hb e he)|exact hlen].
Qed.
End BlockParameterFrames.
Print Assumptions BlockParameterFrames.parameters.
