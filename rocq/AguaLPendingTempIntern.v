(** Every successful lv_intern return passes the actual 32-bit guard.
    Neither the input handle nor any level interpretation is assumed. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLPendingExprRows AguaLPendingPinReadLevel AguaLPendingWorkerLevelRead
  AguaLPendingTempHandles AguaCheckerSourcePart030 AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLStage AguaLBceLoads AguaLBceState AguaLPendingTempHandles.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingTempIntern.
Local Notation P := AguaCheckerSourceProgram.
Module E := AguaLPendingExprRows.
Module D := AguaLPendingPinReadLevel.
Module L := AguaLPendingWorkerLevelRead.
Lemma limit : U (W 4294967296) = 4294967296.
Proof. reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram W U exec invoke.
Lemma guarded k f args s r t :
  step P (exec P k) (Seq (Call [6%nat] f args)
    (Seq (Ite (Compare Ule (Const (W 4294967296)) (Var 6)) (Stop (Const (W 0))) Skip)
      (Return [Var 6]))) s = Ok (r,t) ->
  Low (hd (W 0) (retVal r)).
Proof.
  intro Run. destruct (D.after _ _ _ _ _ _ _ _ Run) as (u & _ & Tail).
  destruct (E.guard _ _ _ _ _ _ Tail) as [Bound Result].
  change (Ok (U (W 4294967296) <=? U (locals u 6)) = Ok false) in Bound.
  injection Bound as Narrow. rewrite limit in Narrow.
  cbn [step evalArgs evalE bind] in Result. injection Result as Flag Last. subst r.
  exact (proj1 (Z.leb_gt _ _) Narrow).
Qed.
Theorem low k s xs vs t :
  invoke P (exec P k) "lv_intern" xs s = Ok (vs,t) -> Low (hd (W 0) vs).
Proof.
  intro Run. destruct (@invoke_body _ _ _ _ _ _ _ _ L.code Run) as (r & last & Body & Values & _).
  subst vs. destruct k as [|k];[rewrite exec_zero in Body;discriminate|].
  rewrite exec_unroll in Body. cbn [body AguaCheckerSourceFn0982] in Body.
  destruct (D.after _ _ _ _ _ _ _ _ Body) as (u & _ & Rest).
  destruct (E.choose _ _ _ _ _ _ _ Rest eq_refl) as [[_ Zero]|[_ Other]].
  { exact (guarded _ _ _ _ _ _ Zero). }
  destruct (E.choose _ _ _ _ _ _ _ Other eq_refl) as [[_ Param]|[_ More]].
  { exact (guarded _ _ _ _ _ _ Param). }
  destruct (D.after _ _ _ _ _ _ _ _ More) as (v & _ & Branch).
  destruct (E.choose _ _ _ _ _ _ _ Branch eq_refl) as [[_ Succ]|[_ Pair]].
  { exact (guarded _ _ _ _ _ _ Succ). }
  destruct (D.after _ _ _ _ _ _ _ _ Pair) as (w & _ & Last).
  destruct (E.choose _ _ _ _ _ _ _ Last eq_refl) as [[_ Max]|[_ Check]].
  - exact (guarded _ _ _ _ _ _ Max).
  - exact (guarded _ _ _ _ _ _ (proj2 (E.guard _ _ _ _ _ _ Check))).
Qed.
End AguaLPendingTempIntern.
Print Assumptions AguaLPendingTempIntern.low.
