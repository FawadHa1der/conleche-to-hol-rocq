(** Both application-inference grades preserve exact cached executions
    when all six recursive callbacks agree pointwise. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax BlockInstall CachedState CachedCoreCalls CachedInferenceSpine CachedPointwise.
Import ListNotations.
Unset Implicit Arguments.
Module CachedViewSpine.
Import BlockInstallation CachedState CachedPointwise.
Section Calls.
Variables(p q:CachedCoreCalls.CoreFnsI).
Hypothesis Calls:CachedPointwise.Calls p q.
Theorem argument_eq d a ta ty:Same(CachedInferenceSpine.defeqArgI p d a ta ty)(CachedInferenceSpine.defeqArgI q d a ta ty).
Proof.
 unfold CachedInferenceSpine.defeqArgI;destruct(CoreInference.CoreInference.isEagerReduce a);
 [exact(equal_eager p q Calls d ta ty)|exact(equal p q Calls d ta ty)].
Qed.
Theorem argument full d a ty:Same(CachedInferenceSpine.checkArgI full p d a ty)(CachedInferenceSpine.checkArgI full q d a ty).
Proof.
 unfold CachedInferenceSpine.checkArgI;destruct full;[|apply reflexive].
 apply bind_same;[exact(infer p q Calls d a)|intro ta].
 apply bind_same;[apply argument_eq|intro;apply reflexive].
Qed.
Theorem spine args:forall full d ty acc,
 Same(CachedInferenceSpine.inferSpine full p d ty acc args)(CachedInferenceSpine.inferSpine full q d ty acc args).
Proof.
 induction args as[|x xs IH];intros full d ty acc;[apply reflexive|].
 assert(Fallback:forall t,Same
  (bindC(CachedReverseBulk.CachedReverseBulk.instListRevM t acc 0)(fun t'=>bindC(CachedCoreCalls.whnf p d t')(fun w=>match w with
   |EForall dom body=>bindC(CachedInferenceSpine.checkArgI full p d x dom)(fun _=>CachedInferenceSpine.inferSpine full p d body[x]xs)
   |_=>fun _=>fail Invalid FormerTelescope end)))
  (bindC(CachedReverseBulk.CachedReverseBulk.instListRevM t acc 0)(fun t'=>bindC(CachedCoreCalls.whnf q d t')(fun w=>match w with
   |EForall dom body=>bindC(CachedInferenceSpine.checkArgI full q d x dom)(fun _=>CachedInferenceSpine.inferSpine full q d body[x]xs)
   |_=>fun _=>fail Invalid FormerTelescope end)))).
 {intro t;apply bind_same;[apply reflexive|intro t'].
  apply bind_same;[exact(normal p q Calls d t')|intro w];destruct w;try apply reflexive.
  apply bind_same;[apply argument|intro;apply IH]. }
 destruct ty;cbn[CachedInferenceSpine.inferSpine];try apply Fallback.
 apply bind_same;[apply reflexive|intro dom].
 apply bind_same;[apply argument|intro;apply IH].
Qed.
End Calls.
End CachedViewSpine.
Print Assumptions CachedViewSpine.spine.
