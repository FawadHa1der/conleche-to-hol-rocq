(** Complete actual Return precondition from WF and the concrete physical
    frame. The direct selector uses tempsEs, not fallback argument slots. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith micromega.Lia.
From ConLeche Require Import AguaL AguaLTemps AguaLActualTemps AguaLCompileContext AguaLCompileValues AguaLCompilerWF AguaLTable
  AguaLFramedState AguaLWFReturnInputs AguaLPhysicalLayout AguaLPhysicalResultLayout AguaLActualReturn AguaLReturnFallback.
Import AguaLTemps AguaLActualTemps AguaLCompileContext AguaLCompileValues AguaLCompilerWF AguaLTable
  AguaLFramedState AguaLWFReturnInputs AguaLPhysicalLayout AguaLPhysicalResultLayout AguaLActualReturn AguaLReturnFallback.
Set Implicit Arguments.
Module AguaLPhysicalReturnPre.
Lemma tempsArgs_slots es : forall i,(i+List.length es<=Nat.max i (tempsArgs i es))%nat.
Proof. induction es; intro i; cbn [tempsArgs List.length]; [lia|pose proof (IHes (i+1)%nat); lia]. Qed.
Theorem physical_return_pre G c l d F budget es : LayoutOk G -> FramedState G c l d F budget ->
  forallb (exprWF (localsCount c) (layoutTable G)) es=true -> (resultCount c<=nres (layoutTable G))%nat ->
  (tempsS (allocation c) (resultCount c) (AguaL.Return es)<=budget)%nat ->
  ActualReturnPre c (AguaLPhysicalTableState.AguaLPhysicalTableState.layoutWorld G) l d es budget.
Proof.
  intros L State WF Count Bound; unfold ActualReturnPre; cbn [tempsS] in Bound.
  destruct (retOk (allocation c) es (resultCount c)) eqn:Selected.
  - destruct es as [|first rest]; [exact I|]. eapply compiler_direct_pre;
      [exact (framed_compiler State)|exact WF|exact Selected|exact Bound].
  - split.
    + eapply evaluation_args_pre; [exact (framed_evaluation State)|exact WF|lia].
    + eapply physical_result_layout; [exact L|exact (framed_memory State)|exact (framed_projection State)|exact (framed_table State)|
        exact (framed_bounds State)|exact (framed_temps_fit State)| |exact Count].
      pose proof (tempsArgs_slots es 0); lia.
Qed.
Print Assumptions physical_return_pre.
End AguaLPhysicalReturnPre.
