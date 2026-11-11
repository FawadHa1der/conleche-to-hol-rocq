(** The recursor prefix does not change an outside class key's parameter
    values. Keys are framed at the block parameter depth; the remaining
    motive/minor values lie above it and are removed by source readAt.
    The resulting frame is the exact source class frame. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics BlockParts
  BlockInstall BlockPositivity BlockRecursor OpenTyping SourceFrame FlatPosMono HoleMono FlatFieldTelescope
  GeneratedIHReading SourceTargetClasses.
Import ListNotations.
Unset Implicit Arguments.
Module SourceTargetKeyFrame.
Import BlockInstallation BlockPositivity BlockRecursors OpenTyping SourceFrame FlatPositivityMono.
Section Frame.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(cval:Name->(Name->nat)->V)(env:Env)(phi:Name->nat)(rho:nat->V).
Theorem prefix_read:forall e np values,np<=length values->Frame np e->
  interp cval env phi(HoleMonotonicity.consList values rho)(readAt(length values)e)=
  interp cval env phi(HoleMonotonicity.consList(firstn np values)rho)(readAt np e).
Proof.
  intros e np values bound[scoped[closed leaves]].
  assert(scope:Scoped np e)by(split;[exact(wscoped_range e np scoped)|exact closed]).
  pose proof(GeneratedIHReading.old_read C M H cval env phi e np scope(skipn np values)
    (HoleMonotonicity.consList(firstn np values)rho))as equal.
  rewrite(FlatFieldTelescope.consList_append V(firstn np values)(skipn np values)rho),
    firstn_skipn,length_skipn in equal.
  replace(np+(length values-np))with(length values)in equal by lia;exact equal.
Qed.
Theorem key_values:forall p out c values,length values=InductiveBlocks.rulePrefixAt p c->
  InductiveBlocks.bs_nP p<=length values->
  Forall(Frame(InductiveBlocks.bs_nP p))(majorArgs(SourceTargetClasses.major out c))->
  SourceTargetClasses.keyValues C M H cval env p out phi rho values c=
    map(fun e=>interp cval env phi(HoleMonotonicity.consList(firstn(InductiveBlocks.bs_nP p)values)rho)
      (readAt(InductiveBlocks.bs_nP p)e))(majorArgs(SourceTargetClasses.major out c)).
Proof.
  intros p out c values count bound frames;unfold SourceTargetClasses.keyValues;rewrite <-count.
  apply map_ext_in;intros e belongs;apply prefix_read;[exact bound|exact(proj1(Forall_forall _ _)frames e belongs)].
Qed.
Context(TupleExt:forall f g:nat->V,(forall n,f n=g n)->f=g).
Theorem outside:forall p out c values,length values=InductiveBlocks.rulePrefixAt p c->
  InductiveBlocks.bs_nP p<=length values->majorMember(SourceTargetClasses.major out c)=None->
  Forall(Frame(InductiveBlocks.bs_nP p))(majorArgs(SourceTargetClasses.major out c))->
  SourceTargetClasses.frame C M H cval env p out phi rho values c=
    HoleMonotonicity.consList
      (map(fun e=>interp cval env phi(HoleMonotonicity.consList(firstn(InductiveBlocks.bs_nP p)values)rho)
        (readAt(InductiveBlocks.bs_nP p)e))(majorArgs(SourceTargetClasses.major out c)))rho.
Proof.
  intros p out c values count bound none frames.
  rewrite(SourceTargetClasses.outside_frame C M H cval env p out phi rho TupleExt values c none count).
  rewrite(key_values p out c values count bound frames);reflexivity.
Qed.
End Frame.
End SourceTargetKeyFrame.
Print Assumptions SourceTargetKeyFrame.outside.
