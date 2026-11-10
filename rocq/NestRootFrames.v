(** Canonical positivity roots are framed directly from stored source
    scopes and checked former syntax, without a temporary semantic model. *)
From Stdlib Require Import Lists.List micromega.Lia.
From ConLeche Require Import Syntax BlockInstall BlockPositivity BlockHoleFacts SourceFrame SourceScopes
  SourceOpenBindings HoleBindingSyntax NestStoredConstructors NestLookupBlock.
Import ListNotations.
Unset Implicit Arguments.
Module NestRootFrames.
Import BlockInstallation BlockPositivity SourceFrame.
Theorem context:forall env find p cvs ctx holes,SourceScopes.Scoped env->
  (forall n,find n=Env_find env n)->Forall NestStoredConstructors.Closed cvs->
  blockNestCtx p cvs find=ret(ctx,holes)->
  (forall n,ctxFind ctx n=Env_find env n)/\length(ctxNames ctx)=length holes/\
  Forall(Frame(hiAt ctx 0))(ctxParams ctx++holes).
Proof.
  intros env find p cvs ctx holes hs hf hc hr.
  pose proof(HoleBindingSyntax.block p cvs find ctx holes
    ltac:(intros cv hin;exact(proj1(Forall_forall _ _)hc cv hin))
    ltac:(intros n cv info hn;rewrite hf in hn;destruct(proj1(hs n(CIInd cv info)hn))as[hl[hfree hb]];exact(conj hfree hb))hr)as hvars.
  destruct(BlockHoleFacts.blockNestCtx_shapes _ _ _ _ _ hr)as[hn[hl[hp[hlen hh]]]].
  pose proof(proj1(BlockHoleFacts.nestHoles_vars ctx holes hh))as hholes.
  assert(hdepth:length(ctxParams ctx++holes)=hiAt ctx 0)by(rewrite length_app,hlen,hholes;unfold hiAt;lia).
  split;[intro n;rewrite(NestLookupBlock.context_find p cvs find ctx holes hr);apply hf|split;[symmetry;exact hholes|]].
  rewrite <-hdepth;apply Forall_forall;intros e he;exact(HoleBindingSyntax.frame_member _ hvars e he).
Qed.
End NestRootFrames.
Print Assumptions NestRootFrames.context.
