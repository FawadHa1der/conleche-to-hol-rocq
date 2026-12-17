(** Successful substitution only produces small handles and well-founded
    temporary records with non-parameter tags. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLPendingExprRows AguaLPendingPinReadLevel AguaLPendingParamRead
  AguaLPendingTempHandles AguaLPendingTempReads AguaLPendingTempLookup
  AguaLPendingTempSubFrame AguaLPendingTempSubCalls
  AguaCheckerSourcePart029 AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLPendingTempHandles AguaLPendingTempSubFrame AguaLPendingTempSubCalls.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingTempSub.
Module R := AguaLPendingTempReads.
Module V := AguaLPendingTempLookup.
Module E := AguaLPendingExprRows.
Module D := AguaLPendingPinReadLevel.
Local Notation P := AguaCheckerSourceProgram.
Lemma code : lookup P "lp_substl" = Some AguaCheckerSourceFn0950.
Proof. reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram U W add invoke exec X64Words.eqb.

Lemma body_read k s r t :
  Sub k -> R.Succ (heap s) -> Vector s -> Handle (heap s) (locals s 0) ->
  step P (exec P k) (body AguaCheckerSourceFn0950) s = Ok (r,t) ->
  Reply (heap s) r t.
Proof.
  intros IH Width Span Input Run. cbn [body AguaCheckerSourceFn0950] in Run.
  destruct (D.after _ _ _ _ _ _ _ _ Run) as (u & Start & Rest).
  destruct (node k s u Width Span Input Start) as (Mem & Vec & Original & Kids).
  rewrite <- Mem in Width |- *.
  destruct (E.choose _ _ _ _ _ _ _ Rest eq_refl) as [[_ Zero]|[_ More]].
  { exact (simple k 0 u r t Original Zero). }
  destruct (E.choose _ _ _ _ _ _ _ More eq_refl) as [[_ Param]|[Tag Recursive]].
  { exact (param k u r t Vec Original Param). }
  change (Ok (X64Words.eqb (locals u 5) (W 4)) = Ok false) in Tag.
  injection Tag as Diff. apply X64Words.eqb_false in Diff.
  destruct (Kids Diff) as [A B].
  destruct (D.after _ _ _ _ _ _ _ _ Recursive) as (v & First & Branch).
  destruct (descend k 8 6 u v IH Width Vec A First) as (Left & X & Registers).
  refine (prior _ v _ _ Left _).
  destruct (E.choose _ _ _ _ _ _ _ Branch eq_refl) as [[_ Unary]|[_ Binary]].
  { refine (finish _ _ _ _ _ _ _ (W 1) (locals v 8) (W 0) _ _ X _ Unary).
    - reflexivity.
    - exact (proj1 (X64Words.eqb_false _ _) AguaLPendingParamRead.tag1).
    - exact (Small _ _ zero). }
  assert (RightInput : Handle (heap v) (locals v 7)).
  { rewrite (Registers 7%nat eq_refl). exact (survive _ _ _ (proj1 Left) B). }
  assert (VectorV : Vector v).
  { unfold Vector. rewrite (Registers 3%nat eq_refl),(Registers 4%nat eq_refl).
    exact (vector _ _ _ _ Left Vec). }
  destruct (D.after _ _ _ _ _ _ _ _ Binary) as (w & Second & Pair).
  destruct (descend k 9 7 v w IH (width _ _ Left Width) VectorV RightInput Second)
    as (Right & Y & Registers').
  refine (prior _ w _ _ Right _).
  refine (finish _ _ _ _ _ _ _ (locals w 5) (locals w 8) (locals w 9) _ _ _ Y Pair).
  - reflexivity.
  - rewrite (Registers' 5%nat eq_refl),(Registers 5%nat eq_refl). exact Diff.
  - rewrite (Registers' 8%nat eq_refl). exact (survive _ _ _ (proj1 Right) X).
Qed.
Theorem sub k : Sub k.
Proof.
  induction k as [|k IH]; intros xs s vs t Width Span Input Run;
    destruct (@invoke_body _ _ _ _ _ _ _ _ code Run) as (r & u & Body & Values & Last).
  - rewrite exec_zero in Body. discriminate Body.
  - rewrite exec_unroll in Body. subst vs t.
    exact (body_read k (State (heap s) (localsInit xs)) _ _ IH Width Span Input Body).
Qed.
End AguaLPendingTempSub.
Print Assumptions AguaLPendingTempSub.sub.
