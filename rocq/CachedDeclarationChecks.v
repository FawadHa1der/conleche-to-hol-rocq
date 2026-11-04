(** Shared-state type/value checks used by the cached declaration and
    deferred-value drivers. The monad is CheckCM throughout, so every
    recursive query sees entries learned by preceding queries. *)
From ConLeche Require Import Syntax BlockInstall CoreReduction CoreKnot SourceCheckerSplit
  CachedState CachedCoreCalls CachedBinderInference.
Unset Implicit Arguments.
Module CachedDeclarationChecks.
Import BlockInstallation CachedState.
Definition lift{A}(x:Result A):CheckCM A:=fun s=>bind x(fun a=>ret(a,s)).
Definition typeI r cv:CheckCM Level:=
  bindC(CachedCoreCalls.infer r 0(cv_type cv))(CachedBinderInference.ensureSortI r 0).
Definition valueI r cv value:CheckCM unit:=
  bindC(CachedCoreCalls.infer r 0 value)(fun vt=>
  bindC(CachedCoreCalls.defeq r 0 vt(cv_type cv))(fun ok=>lift(guard ok Invalid CoreReductionUnsupported))).
Definition constantI r env cv:CheckCM unit:=
  bindC(lift(SourceCheckerSplit.installHeader env cv))(fun _=>bindC(typeI r cv)(fun _=>retC tt)).
Definition checkedValueI r env cv value:CheckCM unit:=
  bindC(lift(SourceCheckerSplit.installValueGuards env cv value))(fun _=>valueI r cv value).
Definition groupI r env(g:SourceCheckerSplit.ValueGroup):CheckCM unit:=
  bindC(typeI r(SourceCheckerSplit.header g))(fun u=>
  bindC(lift(match SourceCheckerSplit.kind g with
    |SourceCheckerSplit.TheoremValue=>SourceCheckerSplit.theoremGuards env(SourceCheckerSplit.header g)(SourceCheckerSplit.value g)u
    |_=>ret tt end))(fun _=>valueI r(SourceCheckerSplit.header g)(SourceCheckerSplit.value g))).
Definition typePure r env cv:=
  bind(CoreReduction.infer r env 0(cv_type cv))(CoreReduction.ensureSort r env 0).
Lemma lift_run:forall A(x:Result A)s a out,lift x s=ret(a,out)->x=ret a /\out=s.
Proof. intros A[error|v]s a out h;[discriminate|inversion h;auto]. Qed.
Lemma bind_run:forall A B(x:CheckCM A)(f:A->CheckCM B)s b out,
  bindC x f s=ret(b,out)->exists a post,x s=ret(a,post) /\f a post=ret(b,out).
Proof. intros;unfold bindC in H;apply bind_ok in H as[[a post][hx hf]];exists a,post;auto. Qed.
Lemma typeCheck_reference:forall r env cv,SourceCheckerSplit.typeCheck(CoreReduction.checkerOps r)env cv=
  bind(typePure r env cv)(fun _=>ret tt).
Proof. intros;unfold SourceCheckerSplit.typeCheck,typePure;rewrite SourceCheckerSplit.bind_assoc;reflexivity. Qed.
Lemma group_reference:forall r env g,SourceCheckerSplit.checkValueGroup(CoreReduction.checkerOps r)env g=
  bind(typePure r env(SourceCheckerSplit.header g))(fun u=>
    bind(match SourceCheckerSplit.kind g with
      |SourceCheckerSplit.TheoremValue=>SourceCheckerSplit.theoremGuards env(SourceCheckerSplit.header g)(SourceCheckerSplit.value g)u
      |_=>ret tt end)(fun _=>SourceCheckerSplit.valueCheck(CoreReduction.checkerOps r)env(SourceCheckerSplit.header g)(SourceCheckerSplit.value g))).
Proof. intros;unfold SourceCheckerSplit.checkValueGroup,typePure;rewrite SourceCheckerSplit.bind_assoc;reflexivity. Qed.
End CachedDeclarationChecks.
Print Assumptions CachedDeclarationChecks.group_reference.
