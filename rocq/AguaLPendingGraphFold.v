(** The hypotheses refer to the successful calls in a prefix of the
    installation fold, including the accumulator and heap at that entry. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLInstallFoldOrdered AguaCheckerSourceProgram
  AguaLPendingGraphState AguaLPendingGraphStep.
Import ListNotations X64Words AguaL AguaLInstallFoldOrdered AguaLPendingGraphState.
Open Scope string_scope.
Open Scope nat_scope.
Unset Implicit Arguments.
Module AguaLPendingGraphFold.

Local Opaque AguaCheckerSourceProgram exec invoke W U.

Definition Steps x lo hi acc initial :=
  forall i v fuel start values next,
    lo <= i < hi ->
    Ordered AguaCheckerSourceProgram "install_decl_step" lo i acc initial v (heap start) ->
    invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel)
      "install_decl_step" [W (Z.of_nat i);v] start = Ok (values,next) ->
    forall y, Observed y (heap start) -> Closed y -> Grows x y ->
      AguaLPendingGraphStep.Step y fuel (W (Z.of_nat i)) v start.

Theorem install lo hi acc m result final :
  Ordered AguaCheckerSourceProgram "install_decl_step" lo hi acc m result final ->
  forall x, Observed x m -> Closed x -> Steps x lo hi acc m -> Grown x final.
Proof.
  intro Calls. induction Calls as [i v h|
    i limit v h fuel start returned middle answer last Less Begin Call Tail IH];
    intros x Now Off Rules.
  - exists x. exact (conj Now (conj Off (AguaLPendingGraphState.refl _))).
  - assert (First : Ordered AguaCheckerSourceProgram "install_decl_step"
        i i v h v (heap start)) by (rewrite Begin; constructor).
    rewrite <- Begin in Now.
    destruct (AguaLPendingGraphStep.declaration x fuel (W (Z.of_nat i)) v start returned middle
      Now Off (Rules i v fuel start returned middle ltac:(lia) First Call x Now Off
        (AguaLPendingGraphState.refl _)) Call) as (y & After & Shut & More).
    assert (Next : Steps y (Datatypes.S i) limit (hd (W 0) returned) (heap middle)).
    { intros j w k s replies t Inside Pre Invoke z Data End Grow.
      exact (Rules j w k s replies t ltac:(lia)
        (AguaLInstallFoldOrdered.next AguaCheckerSourceProgram "install_decl_step"
          i j v h fuel start returned middle w (heap s) ltac:(lia) Begin Call Pre)
        Invoke z Data End (AguaLPendingGraphState.trans _ _ _ More Grow)). }
    destruct (IH y After Shut Next) as (z & Data & End & Final).
    exists z. exact (conj Data (conj End (AguaLPendingGraphState.trans _ _ _ More Final))).
Qed.

End AguaLPendingGraphFold.
Print Assumptions AguaLPendingGraphFold.install.
