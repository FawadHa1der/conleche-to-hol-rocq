(** Actual outside-class pin checks fix the same parameter frame after
    model growth. Every argument is read through its original inference
    call and parameter context, without transferring a checker service. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  BlockParts BlockInstall BlockPositivity BlockRecursor BlockRecCheck OpenTyping SourceClaims SourceFrame
  SourceVariableBindings SourceBindingContext SourceOpenBindings ClassGeneratedInputs ClassPinRuns
  SourceModelExtension SourceTargetClasses SourceTargetKeyFrame HoleMono.
Import ListNotations.
Unset Implicit Arguments.
Module SourceClassFrameExtension.
Import BlockInstallation BlockPositivity BlockRecursors GeneratedRecursorCheck OpenTyping.
Lemma pins:forall args ops env d,targetPinTys ops env d args=ret tt->
  Forall(fun a=>exists ty,opInfer ops env d a=ret ty)args.
Proof.
  induction args as[|a args IH];intros ops env d run;[constructor|].
  cbn[targetPinTys]in run;apply bind_ok in run as[ty[inferred rest]].
  constructor;[exists ty;exact inferred|exact(IH ops env d rest)].
Qed.
Section Frame.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Context(TupleExt:forall f g:nat->V,(forall n,f n=g n)->f=g).
Variables(env:Env)(model:EnvModel env)(next:Env)(nextval:Name->(Name->nat)->V).
Local Abbreviation cv:=(em_cval model).
Hypothesis growth:SourceModelExtension.Holds env cv next nextval.
Variables(phi:Name->nat)(ops:CheckerOps).
Hypothesis infer:forall d e ty,opInfer ops env d e=ret ty->SourceClaims.Full env model phi d e ty.
Theorem arguments:forall p params major base xs,
  length params=InductiveBlocks.bs_nP p->ClassGeneratedInputs.Holds ops env p params major->majorMember major=None->
  Sat cv env phi(SourceVariableBindings.ContextOf params)
    (HoleMonotonicity.consList(firstn(InductiveBlocks.bs_nP p)xs)base)->
  map(fun a=>interp nextval next phi(HoleMonotonicity.consList(firstn(InductiveBlocks.bs_nP p)xs)base)
    (readAt(InductiveBlocks.bs_nP p)a))(majorArgs major)=
  map(fun a=>interp cv env phi(HoleMonotonicity.consList(firstn(InductiveBlocks.bs_nP p)xs)base)
    (readAt(InductiveBlocks.bs_nP p)a))(majorArgs major).
Proof.
  intros p params major base xs count[facts[pinCalls[frames known]]]outside sat.
  destruct(pinCalls outside)as[pinRun application].
  pose proof(pins _ _ _ _ pinRun)as pinTypes.
  apply map_ext_in;intros a member.
  pose proof(proj1(Forall_forall _ _)frames a member)as framed.
  pose proof(SourceVariableBindings.exact_bindings params a(proj1(Forall_forall _ _)known a member))as bindings.
  rewrite count in bindings.
  destruct(SourceBindingContext.context cv env phi(InductiveBlocks.bs_nP p)(SourceVariableBindings.ContextOf params)a
    ltac:(rewrite SourceVariableBindings.context_length;exact count)framed bindings)as[context leaves].
  destruct(proj1(Forall_forall _ _)pinTypes a member)as[ty inferred].
  destruct(infer _ _ _ inferred framed)as[typeFrame[subset semantic]].
  pose proof(proj1(semantic _ _ context sat(leaves _ sat)))as denoted.
  exact(proj1(SourceModelExtension.denotation env cv next nextval growth _ phi _ denoted)).
Qed.
Theorem checked:forall p params out c base xs,
  length params=InductiveBlocks.bs_nP p->
  ClassGeneratedInputs.Holds ops env p params(SourceTargetClasses.major out c)->
  majorMember(SourceTargetClasses.major out c)=None->
  length xs=InductiveBlocks.rulePrefixAt p c->InductiveBlocks.bs_nP p<=length xs->
  Sat cv env phi(SourceVariableBindings.ContextOf params)
    (HoleMonotonicity.consList(firstn(InductiveBlocks.bs_nP p)xs)base)->
  SourceTargetClasses.frame C M H nextval next p out phi base xs c=
    SourceTargetClasses.frame C M H cv env p out phi base xs c.
Proof.
  intros p params out c base xs count inputs outside size enough sat.
  pose proof(proj1(proj2(proj2 inputs)))as frames.
  rewrite(SourceTargetKeyFrame.outside C M H nextval next phi base TupleExt p out c xs size enough outside frames),
    (SourceTargetKeyFrame.outside C M H cv env phi base TupleExt p out c xs size enough outside frames).
  f_equal;exact(arguments p params(SourceTargetClasses.major out c)base xs count inputs outside sat).
Qed.
End Frame.
End SourceClassFrameExtension.
Print Assumptions SourceClassFrameExtension.checked.
