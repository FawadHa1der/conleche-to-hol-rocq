(** Finite stack interval and source observations for the actual compileArgs
    recursion. Each stored argument occupies its compiler-assigned slot;
    later expressions use a strictly later temporary interval. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64Hoare X64Ownership X64Frames
  AguaL AguaLCompilerLeaf AguaLTemps AguaLCompileExpr AguaLArithmetic AguaLTier AguaLExprFacts AguaLExprContract.
Import ListNotations X64Words X64 X64Memory X64Hoare X64Ownership X64Frames
  AguaLCompilerLeaf AguaLTemps AguaLCompileExpr AguaLArithmetic AguaLTier AguaLExprFacts AguaLExprContract.
Set Implicit Arguments.
Module AguaLArgsContract.
Definition argsRegion ctx d i es := tempRegion (regs d RSP) (localCount ctx) i (tempsArgs i es-i).
Record ArgsPre ctx w l d i es budget : Prop := {
  args_bound : (tempsArgs i es<=budget)%nat;
  args_fit : (8*Z.of_nat (localCount ctx+budget)<=wordModulus)%Z;
  args_reserve : Reserves (regs d RSP) (localCount ctx) budget d;
  args_facts : forall e,In e es -> Facts ctx w l d e;
  args_safe : forall e,In e es -> Safe ctx w l d e (argsRegion ctx d i es);
  args_layouts : forall e,In e es -> Layouts ctx e;
  args_cached : CachedTier ctx l d
}.
Definition SavedArgs ctx d i vs := forall j v,nth_error vs j=Some v ->
  load 8 (dmem d) (addr d (tmp ctx (i+j)))=Some (U v).
Record ArgsResult ctx d i es vs t : Prop := {
  args_frame : Frame (argsRegion ctx d i es) d t;
  args_values : SavedArgs ctx t i vs
}.
Lemma args_region_head ctx d i e es q : footprint ctx d e i q -> argsRegion ctx d i (e::es) q.
Proof. unfold footprint,argsRegion; cbn [tempsArgs]; apply temp_mono; lia. Qed.
Lemma args_region_slot ctx d i e es q : region (tmpAddr (regs d RSP) (localCount ctx) i) 8 q ->
  argsRegion ctx d i (e::es) q.
Proof. intro R; apply temp_one in R; unfold argsRegion; cbn [tempsArgs]; eapply temp_mono; [| |exact R]; lia. Qed.
Lemma args_region_tail ctx d i e es q : argsRegion ctx d (i+1) es q -> argsRegion ctx d i (e::es) q.
Proof.
  unfold argsRegion,tempRegion; intros [j [[Lo Hi] R]]; exists j; split; [|exact R].
  cbn [tempsArgs]; lia.
Qed.
Lemma args_pre_head ctx w l d i e es budget : ArgsPre ctx w l d i (e::es) budget -> Pre ctx w l d e i budget.
Proof.
  intro P; constructor.
  - pose proof (args_bound P); cbn [tempsArgs] in H; lia.
  - exact (args_fit P).
  - exact (args_reserve P).
  - apply (args_facts P); now left.
  - eapply safe_mono; [apply args_region_head|apply (args_safe P); now left].
  - apply (args_layouts P); now left.
  - exact (args_cached P).
Qed.
Lemma args_pre_tail ctx w l d t i e es budget : ArgsPre ctx w l d i (e::es) budget ->
  Frame (argsRegion ctx d i (e::es)) d t -> Keeps d t -> ArgsPre ctx w l t (i+1) es budget.
Proof.
  intros P F K; assert (SP : regs t RSP=regs d RSP) by (exact (frame_rsp F)).
  constructor.
  - pose proof (args_bound P); cbn [tempsArgs] in H; lia.
  - exact (args_fit P).
  - rewrite SP; eapply reserves_keeps; [exact (args_reserve P)|exact K].
  - intros a A; eapply facts_frame; [apply (args_facts P); now right|apply (args_safe P); now right|exact F].
  - intros a A; unfold argsRegion; rewrite SP; eapply safe_mono;
      [apply args_region_tail|eapply safe_frame; [apply (args_safe P); now right|exact F]].
  - intros a A; apply (args_layouts P); now right.
  - eapply cachedTier_frame; [exact (args_cached P)|exact F].
Qed.
Lemma args_tail_saved ctx d t i es budget v :
  (i+1<=budget)%nat -> (tempsArgs (i+1) es<=budget)%nat ->
  (8*Z.of_nat (localCount ctx+budget)<=wordModulus)%Z ->
  Frame (argsRegion ctx d (i+1) es) d t ->
  load 8 (dmem d) (addr d (tmp ctx i))=Some (U v) ->
  load 8 (dmem t) (addr t (tmp ctx i))=Some (U v).
Proof.
  intros Start Bound Fit F Saved.
  unfold tmp; rewrite (AguaLCompilerCompose.AguaLCompilerCompose.slot_rsp_frame _ F).
  change (load 8 (dmem t) (addr d (tmp ctx i))=Some (U v)).
  rewrite (@frame_load (argsRegion ctx d (i+1) es) d t (addr d (tmp ctx i)) 8 F).
  - exact Saved.
  - unfold tmp; rewrite tmpAddr_slot; unfold argsRegion; apply temp_spill_disjoint; lia.
Qed.
Print Assumptions args_pre_tail.
End AguaLArgsContract.
