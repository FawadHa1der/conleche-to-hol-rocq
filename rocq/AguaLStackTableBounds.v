(** The actual stackTable contains only checked conservative frame sizes.
    Consequently even calling-function stack thresholds cannot wrap. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLCompileContext AguaLFunctionAllocation AguaLFunctionTrees AguaLFunctionTreeAll
  AguaLCompileFunction AguaLCompilerWF AguaLNoCallStackFacts AguaLProgramFunctionFacts AguaLWFReads.
Import ListNotations X64Words AguaLCompileContext AguaLFunctionAllocation AguaLFunctionTrees AguaLFunctionTreeAll
  AguaLCompileFunction AguaLCompilerWF AguaLNoCallStackFacts AguaLProgramFunctionFacts AguaLWFReads.
Open Scope nat_scope.
Set Implicit Arguments.
Module AguaLStackTableBounds.
Local Opaque maxOff.
Definition frameCheck fd := (8*functionFrame fd+8<?maxOff).
Definition stackCheckValue (_:N) F := (8*F+8<?maxOff).
Lemma empty_stack_bound : 8<maxOff.
Proof. apply Nat2Z.inj_lt; rewrite maxOff_Z; cbn [Z.of_nat]; lia. Qed.
Theorem program_frames_checked p t : programWF t p=true -> forallb (fun ffd=>frameCheck (snd ffd)) p=true.
Proof.
  intro Program; unfold programWF in Program; rewrite !andb_true_iff in Program; destruct Program as [[All _] _].
  apply forallb_forall; intros [f fd] Member; cbn [snd]; unfold frameCheck; apply Nat.ltb_lt.
  pose proof (proj1 (forallb_forall _ _) All (f,fd) Member) as WF; cbn [snd] in WF.
  eapply Nat.le_lt_trans; [|exact (proj2 (proj2 (@functionWF_parts p t fd WF)))].
  apply Nat.add_le_mono_r,Nat.mul_le_mono_l,actual_frame_conservative.
Qed.
Lemma stack_tree_checked entry p table : forallb (fun ffd=>frameCheck (snd ffd)) p=true ->
  stackTree entry p=Some table -> treeAll stackCheckValue table=true.
Proof.
  revert table; induction p as [|[f fd] p IH]; intros table Frames Built; cbn [stackTree] in Built.
  - inversion Built; reflexivity.
  - cbn [forallb snd] in Frames; apply andb_true_iff in Frames; destruct Frames as [Frame Rest].
    destruct (stackTree entry p) as [tail|] eqn:Tail; [|discriminate].
    destruct (skipsCheck entry f fd).
    + eapply tree_insert_all; [apply (IH tail Rest eq_refl)|exact Frame|exact Built].
    + inversion Built; subst table; apply (IH tail Rest eq_refl).
Qed.
Theorem stack_table_checked entry p t : programWF t p=true -> treeAll stackCheckValue (stackTable entry p)=true.
Proof.
  intro Program; unfold stackTable; destruct (stackTree entry p) as [table|] eqn:Built; [|reflexivity].
  eapply stack_tree_checked; [eapply program_frames_checked,Program|exact Built].
Qed.
Theorem stack_table_value_bound entry p t f : programWF t p=true -> 8*stackOf (stackTable entry p) f+8<maxOff.
Proof.
  intro Program; pose proof (@stack_table_checked entry p t Program) as All; unfold stackOf.
  destruct (treeFind (nameCode f) (stackTable entry p)) as [F|] eqn:Found.
  - apply Nat.ltb_lt; exact (@tree_all_find stackCheckValue (stackTable entry p) (nameCode f) F All Found).
  - exact empty_stack_bound.
Qed.
Lemma statement_need_bound stacks s limit : 8<limit -> (forall f,8*stackOf stacks f+8<limit) -> 8*statementNeed stacks s+8<limit.
Proof.
  intros Zero All; induction s; cbn [statementNeed]; try exact Zero; try exact IHs; try apply All.
  all: rewrite <-Nat.mul_max_distr_l,<-Nat.add_max_distr_r; apply Nat.max_lub_lt; assumption.
Qed.
Theorem program_threshold_fits p t entry f fd table default results : programWF t p=true -> AguaL.lookup p f=Some fd ->
  (0<=stackThreshold (functionContext table default results (stackTable entry p) f fd) (functionFrame fd)<wordModulus)%Z.
Proof.
  intros Program Lookup; pose proof (@program_function_wf p t f fd Program Lookup) as WF.
  pose proof (proj2 (proj2 (@functionWF_parts p t fd WF))) as Frame.
  pose proof (actual_frame_conservative fd) as Actual.
  pose proof (@statement_need_bound (stackTable entry p) (AguaL.body fd) maxOff empty_stack_bound (fun g=>@stack_table_value_bound entry p t g Program)) as Need.
  apply Nat2Z.inj_lt in Frame; apply Nat2Z.inj_le in Actual; apply Nat2Z.inj_lt in Need.
  rewrite !Nat2Z.inj_add,!Nat2Z.inj_mul,maxOff_Z in Frame,Need.
  unfold stackThreshold; cbn [functionContext stackNeed]; unfold wordModulus; lia.
Qed.
Print Assumptions program_threshold_fits.
End AguaLStackTableBounds.
