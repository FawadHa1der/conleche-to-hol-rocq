(** At a real pi_* level constructor only its own pre-wrapper
    physical table is needed. The CTL save, clear and restore carry
    the returned word without truncation. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads
  AguaLArenaStoreReflag AguaLPendingTempHandles AguaLPendingTempListPiStore
  AguaLPendingTempListPiZero AguaLPendingTempListPiMax AguaLPendingTempSuccBounds
  AguaLPendingTempIMaxBounds AguaLPendingTempParamBounds AguaCheckerSourceProgram.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads
  AguaLArenaStoreReflag AguaLPendingTempHandles AguaLPendingTempListPiStore.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingTempListPiWrapper.
Local Notation P := AguaCheckerSourceProgram.
Definition name f := match f with
  | Zero => "intern_zero" | Succ => "intern_succ" | Max => "intern_max"
  | IMax => "intern_imax" | Param => "intern_param" end.
Definition inputs f := match f with
  | Zero => [] | Succ | Param => [Var 0] | Max | IMax => [Var 0;Var 1] end.
Definition index f := List.length (inputs f).
Definition code f := let i := index f in let j := Datatypes.S i in
  FunDecl i (Datatypes.S j)
  (Seq (Assign i (Ld64 1 (Const (W 1))))
    (Seq (St64 1 (Const (W 1)) (Const (W 0)))
      (Seq (Call [j] (name f) (inputs f))
        (Seq (St64 1 (Const (W 1)) (Var i)) (Return [Var j]))))).
Lemma found f : lookup P (wrapper f) = Some (code f).
Proof. destruct f;reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram W U exec invoke ld64 set64 bound.
Lemma inner f k s xs vs t :
  Closed f (heap s) -> evalArgs (inputs f) s = Ok xs ->
  invoke P (exec P k) (name f) xs s = Ok (vs,t) ->
  Low (hd (W 0) vs).
Proof.
  intros Table Args Call. destruct f;cbn [inputs evalArgs evalE bind] in Args;
    injection Args as Eq;subst xs.
  - exact (AguaLPendingTempListPiZero.low _ _ _ _ Table Call).
  - exact (AguaLPendingTempSuccBounds.low _ _ _ _ _ Table Call).
  - exact (AguaLPendingTempListPiMax.low _ _ _ _ _ _ Table Call).
  - exact (AguaLPendingTempIMaxBounds.low _ _ _ _ _ _ Table Call).
  - exact (AguaLPendingTempParamBounds.low _ _ _ _ _ Table Call).
Qed.
Theorem low f k xs s vs t :
  Before f (heap s) ->
  invoke P (exec P k) (wrapper f) xs s = Ok (vs,t) ->
  Low (hd (W 0) vs).
Proof.
  intros Table Run. destruct (@invoke_body _ _ _ _ _ _ _ _ (found f) Run)
    as (r & last & Body & Replies & _).
  destruct k as [|k];[rewrite exec_zero in Body;discriminate|].
  rewrite exec_unroll in Body. cbn [code body step evalE bind heap] in Body.
  destruct (ld64 (heap s) (tier0 1) (W 1)) as [saved|err];cbn [bind heap setLoc] in Body;
    [|discriminate].
  destruct (bound (W 1) (words (heap s) (tier0 1)));cbn [bind] in Body;[|discriminate].
  destruct (bind_ok Body) as [[sig mid] [Execute Tail]].
  destruct (bind_ok Execute) as [args [Args Rest]].
  destruct (bind_ok Rest) as [[values after] [Call Done]].
  injection Done as Flag End. subst sig mid.
  lazymatch type of Call with
  | invoke _ _ _ _ ?inside = _ =>
    pose proof (inner f k inside args values after (cleared f (heap s) Table) Args Call) as Small
  end.
  cbn [step bind setLocs setLoc heap evalE] in Tail.
  destruct (bound (W 1) (words (heap after) (tier0 1)));
    cbn [bind step evalArgs evalE setHeap setLocs setLoc locals] in Tail;[|discriminate].
  try rewrite Nat.eqb_refl in Tail.
  injection Tail as Flag End. subst r vs. exact Small.
Qed.
End AguaLPendingTempListPiWrapper.
Print Assumptions AguaLPendingTempListPiWrapper.found
  AguaLPendingTempListPiWrapper.low.
