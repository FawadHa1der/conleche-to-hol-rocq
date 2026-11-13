(** Closing a stored pin over ready runtime arguments preserves the
    actual source context and grading of every substituted free leaf. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SetTheory Syntax Denotes Semantics BlockInstall BlockPositivity
  IotaExecution MajorPreparation SourceFrame SourceContext SourceConstants SourceIotaCertificates CachedStoredFrames.
Import ListNotations.
Unset Implicit Arguments.
Module SourceClosedSpineContext.
Import BlockInstallation BlockPositivity MajorPreparation SourceFrame SourceContext.
Lemma leaves:forall args e t leaf,In leaf(fvarLeaves(IotaExecution.instSpine args t e))->
  In leaf(fvarLeaves e) \/exists a,In a args /\In leaf(fvarLeaves a).
Proof.
  induction args as[|a args ih];intros e t leaf inside;[left;exact inside|].
  cbn[IotaExecution.instSpine]in inside.
  destruct(ih _ _ _ inside)as[head|[b[member found]]].
  - destruct(instantiate_leaves _ _ _ _ head)as[original|value].
    + left;exact original.
    + right;exists a;split;[left;reflexivity|exact value].
  - right;exists b;split;[right;exact member|exact found].
Qed.
Section Context.
Context{V:Type}{ST:SetTheory V}.
Variables(env:Env)(model:EnvModel env)(phi:Name->nat)(dep:nat)(gamma:list Expr)(rho:nat->V).
Local Abbreviation Good:=(SourceIotaCertificates.Good env model phi dep gamma rho).
Theorem checked:forall args e,length gamma=dep->hasFvar e=false->bvarBound e<=length args->
  Forall Good args->Good(IotaExecution.instSpine args(length args-1)e).
Proof.
  intros args e depth closed bound good.
  assert(frames:Forall(Frame dep)args).
  { apply Forall_forall;intros a member;exact(proj1(proj1(Forall_forall _ _)good a member)). }
  assert(origin:forall leaf,In leaf(fvarLeaves(IotaExecution.instSpine args(length args-1)e))->
    exists a,In a args /\In leaf(fvarLeaves a)).
  { intros leaf inside;destruct(leaves _ _ _ _ inside)as[impossible|actual];[|exact actual].
    rewrite(SourceConstants.closed_leaves _ closed)in impossible;contradiction. }
  split.
  - apply CachedStoredFrames.spine;[exact frames|apply SourceConstants.closed_scoped;exact closed| |exact bound].
    intros leaf impossible;rewrite(SourceConstants.closed_leaves _ closed)in impossible;contradiction.
  - split.
    + split;[exact depth|];intros i ty inside.
      destruct(origin(i,ty)inside)as[a[member found]].
      exact(proj2(proj1(proj2(proj1(Forall_forall _ _)good a member)))i ty found).
    + intros i ty inside;destruct(origin(i,ty)inside)as[a[member found]].
      exact(proj2(proj2(proj1(Forall_forall _ _)good a member))i ty found).
Qed.
End Context.
End SourceClosedSpineContext.
Print Assumptions SourceClosedSpineContext.checked.
