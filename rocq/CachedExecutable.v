(** The actual six-slot memoized CoreC knot, now wired to the complete
    cached inference, normalization and equality bodies. Expr/Bool maps use
    depth-free keys; eager queries transact on their separate memo bank.
    CachedInferenceBody's IO entry explicitly selects inferIO internally,
    encoding the source's previous-record ioView without a second view. *)
From ConLeche Require Import Syntax BlockInstall SourceIndex CoreDefEq CoreKnot
  CachedState CachedEntry CachedCoreCalls CachedInferenceBody CachedCoreLoop CachedNormalLoop CachedEqualityBody.
Unset Implicit Arguments.
Module CachedExecutable.
Import BlockInstallation CachedState CachedEntry CachedCoreCalls.
Fixpoint knot mode fe fuel:CoreFnsI:=match fuel with
  |0=>mkCoreFnsI(fun _ _ _ _=>fail Internal CoreWhnfLoopFuel)
    (fun _ _ _=>fail Internal CoreWhnfLoopFuel)(fun _ _ _=>fail Internal CoreWhnfLoopFuel)
    (fun _ _ _ _=>fail Internal CoreWhnfLoopFuel)(fun _ _ _ _=>fail Internal CoreWhnfLoopFuel)
    (fun _ _ _=>fail Internal CoreWhnfLoopFuel)
  |S n=>mkCoreFnsI
    (fun cheap=>memoEI(if cheap then Cheap else Core)(CachedCoreLoop.bodyI mode(knot mode fe n)fe cheap))
    (memoEI Whnf(CachedNormalLoop.bodyI(knot mode fe n)fe))
    (memoEI Infer(CachedInferenceBody.inferBodyI(knot mode fe n)fe))
    (memoBI(CachedEqualityBody.bodyI mode(knot mode fe n)fe))
    (fun d a b=>withEagerMemos(CoreDefEq.eager mode)
      (memoBI(CachedEqualityBody.bodyI(CoreDefEq.toEager mode)(knot(CoreDefEq.toEager mode)fe n)fe)d a b))
    (memoEI InferIO(CachedInferenceBody.inferBodyIOI(knot mode fe n)fe))end.
Definition core mode fe:=knot mode fe CoreKnot.checkFuel.
Theorem core_memos_separate:forall mode fe n cheap d e,
  whnfCore(knot mode fe(S n))cheap d e=
    memoEI(if cheap then Cheap else Core)(CachedCoreLoop.bodyI mode(knot mode fe n)fe cheap)d e.
Proof. reflexivity. Qed.
Theorem io_memo_separate:forall mode fe n d e,
  inferIO(knot mode fe(S n))d e=memoEI InferIO(CachedInferenceBody.inferBodyIOI(knot mode fe n)fe)d e.
Proof. reflexivity. Qed.
Theorem eager_uses_previous_eager_body:forall mode fe n d a b,
  defeqE(knot mode fe(S n))d a b=withEagerMemos(CoreDefEq.eager mode)
    (memoBI(CachedEqualityBody.bodyI(CoreDefEq.toEager mode)(knot(CoreDefEq.toEager mode)fe n)fe)d a b).
Proof. reflexivity. Qed.
End CachedExecutable.
Print Assumptions CachedExecutable.eager_uses_previous_eager_body.
