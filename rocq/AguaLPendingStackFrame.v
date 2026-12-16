(** Mutual fuel argument. A loop worker can make nested calls with
    smaller fuel on successive iterations. The two outer writers only
    need the loop-worker guarantee at the preceding fuel. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLPendingWorkerGraphCode
  AguaLPendingStackWriters AguaLPendingStackSafe AguaLPendingStackGrow
  AguaLPendingStackSave AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLStage AguaLPendingWorkerGraphCode
  AguaLPendingStackWriters AguaLPendingStackSafe.
Open Scope string_scope.
Open Scope nat_scope.
Unset Implicit Arguments.
Module AguaLPendingStackFrame.
Local Notation P := AguaCheckerSourceProgram.
Module Wrt := AguaLPendingStackWriters.
Module G := AguaLPendingStackGrow.
Module Restore := AguaLPendingStackSave.
Local Opaque AguaCheckerSourceProgram exec.

Lemma no_fuel f vs s replies t :
  invoke P (exec P 0) f vs s = Ok (replies,t) -> False.
Proof.
  unfold invoke. destruct (lookup P f) as [fd|];intro Run;[rewrite exec_zero in Run|];discriminate.
Qed.
Lemma step_calls k :
  Calls k -> G.Work k -> Safe (Datatypes.S k) -> Calls (Datatypes.S k).
Proof.
  intros Prior Loop Checked f vs s replies t Allowed Run.
  apply orb_true_iff in Allowed as [Go|Leaf].
  2: { exact (leaf_frame _ _ _ _ _ _ Leaf Run). }
  destruct (modifies f) eqn:Writer.
  - exact (Restore.save k f vs s replies t Prior Loop (restoring _ Go Writer) Run).
  - destruct (lookup P f) as [fd|] eqn:Lookup.
    2: { unfold invoke in Run. rewrite Lookup in Run. discriminate. }
    destruct (@invoke_body _ _ _ _ _ _ _ _ Lookup Run)
      as (r & last & Body & _ & Final). subst t.
    unfold ordinaryCall in Go. apply andb_true_iff in Go as [Active _].
    assert (Quiet : ordinary f && negb (modifies f) = true) by (rewrite Active,Writer;reflexivity).
    exact (Checked (body fd) (State (heap s) (localsInit vs)) r last
      (Wrt.closed _ Wrt.checked _ _ Lookup Quiet) Body).
Qed.

Lemma induction_fuel k :
  Safe k /\ G.Work k /\ (forall j, j <= k -> Calls j).
Proof.
  induction k as [|k [Checked [Loop Earlier]]].
  - split;[exact AguaLPendingStackSafe.zero|]. split.
    + intros f vs s replies t _ Run. exact (False_rect _ (no_fuel _ _ _ _ _ Run)).
    + intros j Small. assert (j = 0) by lia. subst j.
      intros f vs s replies t _ Run. exact (False_rect _ (no_fuel _ _ _ _ _ Run)).
  - pose proof (Earlier k (Nat.le_refl k)) as Prior.
    pose proof (AguaLPendingStackSafe.next k Checked Prior) as Next.
    split;[exact Next|]. split;[exact (G.work k Earlier)|].
    intros j Small. destruct (Nat.eq_dec j (Datatypes.S k)) as [Last|Less].
    + subst j. exact (step_calls k Prior Loop Next).
    + apply Earlier. lia.
Qed.
Theorem calls k : Calls k.
Proof. exact (proj2 (proj2 (induction_fuel k)) k (Nat.le_refl k)). Qed.
Theorem statements k : Safe k.
Proof. exact (proj1 (induction_fuel k)). Qed.
Theorem workers k : G.Work k.
Proof. exact (proj1 (proj2 (induction_fuel k))). Qed.
End AguaLPendingStackFrame.
Print Assumptions AguaLPendingStackFrame.calls AguaLPendingStackFrame.workers.
