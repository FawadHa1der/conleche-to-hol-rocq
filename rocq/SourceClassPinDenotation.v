(** The original executed class pin checks establish denotation of every
    outside parameter in the entire actual recursor prefix frame. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import SetTheory Syntax Denotes Semantics BlockParts BlockInstall BlockPositivity
  BlockRecursor BlockRecCheck OpenTyping OpenSyntaxFacts SourceClaims SourceFrame SourceVariableBindings
  SourceBindingContext SourceOpenBindings ClassGeneratedInputs ClassPinRuns SourceClassFrameExtension
  HoleMono FlatPosMono CtorReturn ParameterReading FlatFieldTelescope.
Import ListNotations.
Unset Implicit Arguments.
Module SourceClassPinDenotation.
Import BlockInstallation BlockPositivity BlockRecursors GeneratedRecursorCheck OpenTyping OpenSyntaxFacts.
Section Reading.
Context{V:Type}{ST:SetTheory V}.
Variables(env:Env)(model:EnvModel env)(phi:Name->nat)(ops:CheckerOps).
Local Abbreviation cv:=(em_cval model).
Hypothesis infer:forall d e ty,opInfer ops env d e=ret ty->SourceClaims.Full env model phi d e ty.
Theorem arguments:forall p params major base xs,
  length params=InductiveBlocks.bs_nP p->ClassGeneratedInputs.Holds ops env p params major->majorMember major=None->
  Sat cv env phi(SourceVariableBindings.ContextOf params)
    (HoleMonotonicity.consList(firstn(InductiveBlocks.bs_nP p)xs)base)->
  Forall(fun a=>WellDenoted cv env phi(HoleMonotonicity.consList(firstn(InductiveBlocks.bs_nP p)xs)base)
    (readAt(InductiveBlocks.bs_nP p)a))(majorArgs major).
Proof.
  intros p params major base xs count[facts[pinCalls[frames known]]]outside sat.
  destruct(pinCalls outside)as[pinRun application].
  pose proof(SourceClassFrameExtension.pins _ _ _ _ pinRun)as pinTypes.
  apply Forall_forall;intros a member.
  pose proof(proj1(Forall_forall _ _)frames a member)as framed.
  pose proof(SourceVariableBindings.exact_bindings params a(proj1(Forall_forall _ _)known a member))as bindings.
  rewrite count in bindings.
  destruct(SourceBindingContext.context cv env phi(InductiveBlocks.bs_nP p)(SourceVariableBindings.ContextOf params)a
    ltac:(rewrite SourceVariableBindings.context_length;exact count)framed bindings)as[context leaves].
  destruct(proj1(Forall_forall _ _)pinTypes a member)as[ty inferred].
  destruct(infer _ _ _ inferred framed)as[typeFrame[subset semantic]].
  exact(proj1(semantic _ _ context sat(leaves _ sat))).
Qed.
Lemma extend:forall e n,FlatPositivityMono.Scoped n e->forall ys rho,
  WellDenoted cv env phi rho(readAt n e)->
  WellDenoted cv env phi(HoleMonotonicity.consList ys rho)(readAt(n+length ys)e).
Proof.
  intros e n[range bound]ys rho denoted;unfold readAt in *;rewrite closeN_add by lia.
  apply(proj2(WellDenoted_liftN cv env phi(closeN n 0 e)(length ys)0(HoleMonotonicity.consList ys rho))).
  apply(proj2(WellDenoted_ext cv env phi(closeN n 0 e)(ParameterTelescopeReading.shiftE_consList ys rho))).
  exact denoted.
Qed.
Theorem prefix:forall p params major base xs,
  length params=InductiveBlocks.bs_nP p->ClassGeneratedInputs.Holds ops env p params major->majorMember major=None->
  InductiveBlocks.bs_nP p<=length xs->
  Sat cv env phi(SourceVariableBindings.ContextOf params)
    (HoleMonotonicity.consList(firstn(InductiveBlocks.bs_nP p)xs)base)->
  Forall(fun a=>WellDenoted cv env phi(HoleMonotonicity.consList xs base)(readAt(length xs)a))(majorArgs major).
Proof.
  intros p params major base xs count inputs outside enough sat.
  pose proof(arguments p params major base xs count inputs outside sat)as all.
  pose proof(proj1(proj2(proj2 inputs)))as frames.
  apply Forall_forall;intros a member.
  destruct(proj1(Forall_forall _ _)frames a member)as[scoped[bounded leaves]].
  pose proof(extend a(InductiveBlocks.bs_nP p)(conj(SourceFrame.wscoped_range _ _ scoped)bounded)
    (skipn(InductiveBlocks.bs_nP p)xs)(HoleMonotonicity.consList(firstn(InductiveBlocks.bs_nP p)xs)base)
    (proj1(Forall_forall _ _)all a member))as denoted.
  rewrite FlatFieldTelescope.consList_append,firstn_skipn,length_skipn in denoted.
  replace(InductiveBlocks.bs_nP p+(length xs-InductiveBlocks.bs_nP p))with(length xs)in denoted by lia;exact denoted.
Qed.
End Reading.
End SourceClassPinDenotation.
Print Assumptions SourceClassPinDenotation.prefix.
