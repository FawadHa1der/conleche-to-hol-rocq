(** Compositional expression invariant: concrete finite observations,
    disjoint spill storage, and table layout. No execution premise is stored
    in the invariant. Correct is the simulation proposition to be proved. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Hoare X64Ownership X64Frames
  AguaL AguaLTemps AguaLCompileExpr AguaLExprInputs AguaLArithmetic AguaLScalar
  AguaLTier AguaLExprFacts.
Import X64Words X64 X64Hoare X64Ownership X64Frames AguaLTemps AguaLCompileExpr
  AguaLExprInputs AguaLArithmetic AguaLScalar AguaLTier AguaLExprFacts.
Set Implicit Arguments.
Module AguaLExprContract.
Definition footprint ctx d e k := tempRegion (regs d RSP) (localCount ctx) k (tempsE e).
Record Pre ctx w l d e k budget : Prop := {
  pre_bound : (k+tempsE e<=budget)%nat;
  pre_fit : (8*Z.of_nat (localCount ctx+budget)<=wordModulus)%Z;
  pre_reserve : Reserves (regs d RSP) (localCount ctx) budget d;
  pre_facts : Facts ctx w l d e;
  pre_safe : Safe ctx w l d e (footprint ctx d e k);
  pre_layouts : Layouts ctx e;
  pre_cached : CachedTier ctx l d
}.
Definition Correct ctx w l e := forall k budget d v,
  AguaL.evalE e l=AguaL.Ok v -> Pre ctx w l d e k budget ->
  Triple (compileE ctx e k) (fun t=>t=d)
    (fun t=>ValueFrame (footprint ctx d e k) d t v).
Theorem pre_child ctx w l d t e child k j budget :
  Pre ctx w l d e k budget ->
  (k<=j)%nat -> (j+tempsE child<=k+tempsE e)%nat ->
  Facts ctx w l d child -> Safe ctx w l d child (footprint ctx d e k) ->
  Layouts ctx child -> Frame (footprint ctx d e k) d t -> Keeps d t ->
  Pre ctx w l t child j budget.
Proof.
  intros P Start End F S L R K; destruct P as [Bound Fit Reserve _ _ _ Cache].
  assert (SP : regs t RSP=regs d RSP) by (exact (frame_rsp R)).
  constructor.
  - lia.
  - exact Fit.
  - rewrite SP; eapply reserves_keeps; eauto.
  - eapply facts_frame; eauto.
  - unfold footprint; rewrite SP. eapply safe_mono.
    + apply temp_mono; eauto.
    + eapply safe_frame; eauto.
  - exact L.
  - eapply cachedTier_frame; eauto.
Qed.
Theorem pre_initial_child ctx w l d e child k j budget :
  Pre ctx w l d e k budget ->
  (k<=j)%nat -> (j+tempsE child<=k+tempsE e)%nat ->
  Facts ctx w l d child -> Safe ctx w l d child (footprint ctx d e k) ->
  Layouts ctx child -> Pre ctx w l d child j budget.
Proof.
  intros P Start End F S L; eapply pre_child; eauto using frame_refl,keeps_refl.
Qed.
Theorem scalar_correct ctx w l e : Scalar e -> Correct ctx w l e.
Proof.
  intros S k budget d v E [Bound Fit Reserve F Safe L Cache].
  eapply compileE_scalar_correct; eauto using facts_inputs,safe_protects_leaves.
Qed.
Print Assumptions pre_child.
End AguaLExprContract.
