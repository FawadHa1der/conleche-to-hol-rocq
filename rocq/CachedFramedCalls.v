(** Scoped recursive-call contracts for cached-body simulation. These are
    induction interfaces, not new axioms: callers must establish each one.
    A successful call carries its actual successor state and a finite pure
    witness. The output frame can also be recovered from source semantics. *)
From ConLeche Require Import SetTheory Syntax Denotes Semantics BlockInstall
  CoreReduction CoreKnot SourceFrame SourceClaims SourceKnot CachedState CachedEntry
  CachedInvariant CachedCoreCalls CachedSimulation FueledComputations.
Unset Implicit Arguments.
Module CachedFramedCalls.
Import BlockInstallation SourceFrame CachedState CachedEntry CachedInvariant.
Definition Unary mode env field(f:nat->Expr->CheckCM Expr):Prop:=
  forall s d e,CSOK mode env s ->Frame d e ->forall v out,f d e s=ret(v,out) ->
    CSOK mode env out /\Frame d v /\
    exists fuel,unaryCall field(CoreKnot.pureKnot mode fuel)env d e=ret v.
Definition Binary mode env(eager:bool)(f:nat->Expr->Expr->CheckCM bool):Prop:=
  forall s d a b,CSOK mode env s ->Frame d a ->Frame d b ->forall v out,f d a b s=ret(v,out) ->
    CSOK mode env out /\exists fuel,
      (if eager then CoreReduction.defeqE else CoreReduction.defeq)(CoreKnot.pureKnot mode fuel)env d a b=ret v.
Record Related mode env(r:CachedCoreCalls.CoreFnsI):Prop:=mkRelated{
  core:forall cheap:bool,Unary mode env(if cheap then Cheap else Core)(CachedCoreCalls.whnfCore r cheap);
  normal:Unary mode env Whnf(CachedCoreCalls.whnf r);
  inference:Unary mode env Infer(CachedCoreCalls.infer r);
  comparison:Binary mode env false(CachedCoreCalls.defeq r);
  eagerComparison:Binary mode env true(CachedCoreCalls.defeqE r);
  inferenceIO:Unary mode env InferIO(CachedCoreCalls.inferIO r)
}.
Section FromSource.
Context{V:Type}`{ST:SetTheory V}.
Variables(env:Env)(m:EnvModel env)(phi:Name->nat)(mode:CheckMode).
Hypothesis source:forall fuel,SourceKnot.Sound env m phi(CoreKnot.pureKnot mode fuel).
Theorem frame_of_run:forall field fuel d e v,Frame d e ->
  unaryCall field(CoreKnot.pureKnot mode fuel)env d e=ret v ->Frame d v.
Proof.
  intros field fuel d e v hf hr;destruct field;cbn[unaryCall]in hr.
  - exact(proj1(SourceKnot.core_sound env m phi _(source fuel)false d e v hr hf)).
  - exact(proj1(SourceKnot.core_sound env m phi _(source fuel)true d e v hr hf)).
  - exact(proj1(SourceKnot.whnf_sound env m phi _(source fuel)d e v hr hf)).
  - exact(proj1(SourceKnot.infer_sound env m phi _(source fuel)d e v hr hf)).
  - exact(proj1(SourceKnot.io_sound env m phi _(source fuel)d e v hr hf)).
Qed.
Theorem from_simulation:forall field f,
  (forall s d e,CSOK mode env s ->Frame d e ->
    CachedSimulation.Sim mode env s(f d e)(FueledComputations.unary mode env field d e)) ->
  Unary mode env field f.
Proof.
  intros field f hs s d e hc hf v out hr;destruct(hs s d e hc hf v out hr)as[ho[fuel hp]].
  split;[exact ho|split;[eapply frame_of_run;[exact hf|exact hp]|exists fuel;exact hp]].
Qed.
End FromSource.
End CachedFramedCalls.
Print Assumptions CachedFramedCalls.from_simulation.
