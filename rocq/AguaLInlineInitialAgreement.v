(** The actual inliner initialization satisfies the established complete
    definite-assignment simulation. Unread callee locals need not be zeroed. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLDefAssign AguaLDefAssignAgreement AguaLDefAssignSemantics
  AguaLInlineShift AguaLInlineState AguaLInlineBounds AguaLInlineInitialization AguaLInlineParameters.
Import ListNotations X64Words AguaL AguaLDefAssign AguaLDefAssignAgreement AguaLDefAssignSemantics
  AguaLInlineShift AguaLInlineState AguaLInlineBounds AguaLInlineInitialization AguaLInlineParameters.
Open Scope nat_scope.
Set Implicit Arguments.
Module AguaLInlineInitialAgreement.
Definition calleeView o t := State (heap t) (fun x=>locals t (x+o)).
Definition initializeFrame o np c vs t := putParams o 0 vs (zeroFrame o (needZero np c) t).
Lemma callee_view_shifted o caller t : Below o caller t -> ShiftFrame o caller (calleeView o t) t.
Proof. intros [Heap Loc]; split; [split; reflexivity|exact Loc]. Qed.
Lemma initialize_frame_below o np c vs caller t : Below o caller t -> Below o caller (initializeFrame o np c vs t).
Proof. intro Rel; apply put_params_below,zero_frame_below; exact Rel. Qed.
Theorem initialize_frame_agrees o np c vs caller t : List.length vs=np -> Below o caller t ->
  Agree (fun x=>In x (needZero np c)) (seq 0 np) (State (heap caller) (localsInit vs))
    (calleeView o (initializeFrame o np c vs t)).
Proof.
  intros Length [Heap Loc]; split.
  - cbn [calleeView heap]; unfold initializeFrame; rewrite put_params_heap,zero_frame_heap; symmetry; exact Heap.
  - intros x Member; cbn [calleeView locals]; unfold initializeFrame.
    destruct (Nat.lt_ge_cases x np) as [Before|After].
    + symmetry; apply put_params_initial; lia.
    + rewrite put_params_after by lia; destruct Member as [Param|Zero].
      * apply in_seq in Param; lia.
      * rewrite zero_frame_member by exact Zero; unfold localsInit; apply nth_overflow; lia.
Qed.
Theorem initialize_frame_exec p n o np c vs caller t : List.length vs=np -> Below o caller t ->
  Related (Post (fun x=>In x (needZero np c)) (seq 0 np) (fst (stmtDA c (Some (seq 0 np)) [])))
    (exec p n c (State (heap caller) (localsInit vs)))
    (exec p n c (calleeView o (initializeFrame o np c vs t))).
Proof.
  intros Length Rel; apply exec_agreement; [intros x Member; exact Member|].
  apply initialize_frame_agrees; assumption.
Qed.
Print Assumptions initialize_frame_exec.
End AguaLInlineInitialAgreement.
