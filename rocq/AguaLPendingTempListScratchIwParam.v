(** A successful param_levels_go returns a temporary vector. At
    every recursive level the result of intern_param is checked
    before it is prepended using sl_cons. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads
  AguaLArenaSlots AguaLArenaPromotionList AguaLPendingPinReadLevel AguaLPendingExprRows
  AguaLPendingTempHandles AguaLPendingTempIntern AguaLPendingTempListScratchIwVector
  AguaCheckerSourceProgram AguaCheckerSourcePart038.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads
  AguaLArenaSlots AguaLArenaPromotionList AguaLPendingTempHandles AguaLPendingTempListScratchIwVector.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingTempListScratchIwParam.
Local Notation P := AguaCheckerSourceProgram.
Lemma code : lookup P "param_levels_go" = Some AguaCheckerSourceFn1234.
Proof. reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram W U exec invoke run.
Lemma as_run k f args s vs t :
  invoke P (exec P k) f args s = Ok (vs,t) ->
  run P k f args (heap s) = Ok (vs,heap t).
Proof.
  rewrite invoke_from_run. destruct (run P k f args (heap s)) as [[reply m]|err];
    [|discriminate].
  intro Eq. injection Eq as Values End. subst vs t. reflexivity.
Qed.
Definition Result vs t :=
  Vector (heap t) (hd (W 0) vs) (hd (W 0) (tl vs)).
Lemma finish k s r t :
  Low (locals s 4) -> Vector (heap s) (locals s 5) (locals s 6) ->
  step P (exec P k) (Seq (Call [7%nat;8%nat] "sl_cons" [Var 4;Var 5;Var 6])
    (Return [Var 7;Var 8])) s = Ok (r,t) -> Result (retVal r) t.
Proof.
  intros Width Before Run.
  destruct (AguaLPendingPinReadLevel.after _ _ _ _ _ _ _ _ Run) as (a & First & Rest).
  destruct (AguaLPendingPinReadLevel.called _ _ _ _ _ _ First)
    as (args & vs & last & Args & Call & Eq).
  change (Ok [locals s 4;locals s 5;locals s 6] = Ok args) in Args.
  injection Args as Values. subst args a.
  cbn [step evalArgs evalE bind] in Rest. injection Rest as Flag Done. subst t r.
  exact (AguaLPendingTempListScratchIwVector.cons _ _ _ _ _ _ _ (as_run _ _ _ _ _ _ Call) Width Before).
Qed.
Theorem vector k xs s vs t :
  invoke P (exec P k) "param_levels_go" xs s = Ok (vs,t) -> Result vs t.
Proof.
  revert xs s vs t. induction k as [|k IH]; intros xs s vs t Run;
    destruct (@invoke_body _ _ _ _ _ _ _ _ code Run) as (r & u & Body & Values & End);
    [rewrite exec_zero in Body;discriminate|].
  subst t vs. change (Result (retVal r) u).
  rewrite exec_unroll in Body. cbn [body AguaCheckerSourceFn1234] in Body.
  destruct (AguaLPendingExprRows.choose _ _ _ _ _ _ _ Body eq_refl) as [[_ Nil]|[_ More]].
  - destruct (AguaLPendingPinReadLevel.after _ _ _ _ _ _ _ _ Nil) as (mid & _ & Ret).
    cbn [step evalArgs evalE bind] in Ret. injection Ret as Flag Done. subst r.
    intros j Range. change (0 <= j < U (W 0)) in Range. rewrite zero_unsigned in Range. lia.
  - destruct (AguaLPendingPinReadLevel.after _ _ _ _ _ _ _ _ More) as (a & _ & Rest).
    destruct (AguaLPendingPinReadLevel.after _ _ _ _ _ _ _ _ Rest) as (b & _ & Test).
    destruct (AguaLPendingExprRows.guard _ _ _ _ _ _ Test) as [Bound Tail].
    change (Ok (U (W 4294967296) <=? U (locals b 4)) = Ok false) in Bound.
    injection Bound as Small. rewrite AguaLPendingTempIntern.limit in Small.
    destruct (AguaLPendingPinReadLevel.after _ _ _ _ _ _ _ _ Tail) as (c & First & Last).
    destruct (AguaLPendingPinReadLevel.called _ _ _ _ _ _ First)
      as (argv & reply & after & _ & Call & Eq).
    refine (finish k c r u _ _ Last).
    + subst c. change (Low (locals after 4)). rewrite (@invoke_locals _ _ _ _ _ _ _ Call).
      exact (proj1 (Z.leb_gt _ _) Small).
    + subst c. exact (IH _ _ _ _ Call).
Qed.
End AguaLPendingTempListScratchIwParam.
Print Assumptions AguaLPendingTempListScratchIwParam.vector.
