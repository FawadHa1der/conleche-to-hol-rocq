(** Ordinary writes and the hidden worker leaves frame array 53 and
    CTL[56]. The only modifying calls are handled at their boundaries. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaMemoLayout AguaLPendingWorkerGraphCode
  AguaLProtectedArray AguaLProtectedControlCell AguaLProtectedControlIndex
  AguaLPendingMemoSortHits AguaLPendingMemoSortRows AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaMemoLayout AguaLPendingWorkerGraphCode
  AguaLProtectedArray AguaLProtectedControlCell AguaLProtectedControlIndex
  AguaLPendingMemoSortRows.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingMemoSortFrame.
Local Notation P := AguaCheckerSourceProgram.
Local Notation S := AguaLPendingMemoSortHits.schema.
Definition modifies f := String.eqb f "ilpl_put" || String.eqb f "ilpl_clear".
Definition ordinaryCall f := ordinary f && negb (modifies f).
Definition stops f := hidden f || modifies f.
Definition allowed f := ordinaryCall f || stops f.
Fixpoint safe c := match c with
  | Skip | Assign _ _ | Break | Return _ | Stop _ => true
  | St64 a i _ => negb (Nat.eqb a 53) && (negb (Nat.eqb a 1) || controlCellIndexSafe (W 56) i)
  | St32T a _ _ _ => negb (Nat.eqb a 53 || Nat.eqb a 1)
  | Seq a b | Ite _ a b => safe a && safe b
  | While _ a => safe a
  | Call _ f _ => allowed f
  | _ => false
  end.
Fixpoint silent c := match c with
  | Seq a b | Ite _ a b => silent a && silent b
  | While _ a => silent a
  | Call _ f _ => stops f
  | _ => true
  end.
Definition check (p:program) := forallb (fun e =>
  (negb (ordinaryCall (fst e)) || safe (body (snd e))) &&
  (negb (stops (fst e)) || silent (body (snd e)))) p.
Lemma checked : check P = true.
Proof. vm_compute. reflexivity. Qed.
Lemma arrays : ArrayClosed 53 hidden P.
Proof. apply array_program_closed. vm_compute. reflexivity. Qed.
Lemma generation : ControlClosed (W 56) hidden P.
Proof. apply control_program_closed. vm_compute. reflexivity. Qed.
Lemma closed p : check p = true -> forall f fd, lookup p f = Some fd ->
  (ordinaryCall f = true -> safe (body fd) = true) /\
  (stops f = true -> silent (body fd) = true).
Proof.
  induction p as [|[key decl] rest IH]; intros Program owner fd Lookup; [discriminate|].
  cbn [check forallb fst snd] in Program. apply andb_true_iff in Program as [Head Tail].
  cbn [lookup] in Lookup. destruct (String.eqb owner key) eqn:H.
  - apply String.eqb_eq in H. subst owner. injection Lookup as Same. subst fd.
    apply andb_true_iff in Head as [A B]. split.
    + intro Yes. rewrite Yes in A. exact A.
    + intro Yes. rewrite Yes in B. exact B.
  - exact (IH Tail owner fd Lookup).
Qed.
Definition Fixed m t := words t (tier0 53) = words m (tier0 53) /\
  readWord t (tier0 1) (W 56) = readWord m (tier0 1) (W 56).
Lemma same m t : Fixed m t -> Table m -> Grow m t -> Table t.
Proof.
  intros [Array Control] Before More. apply (frame _ _ Before Array);[|exact More].
  unfold memoStamp. cbn [AguaLPendingMemoSortHits.schema memoControl]. rewrite Control. apply Z.le_refl.
Qed.
Local Opaque AguaCheckerSourceProgram W U ld64 exec invoke run.
Lemma hidden_frame k f vs s replies t : hidden f = true ->
  invoke P (exec P k) f vs s = Ok (replies,t) -> Fixed (heap s) (heap t).
Proof.
  intros Select Run.
  exact (conj (call_array_preserved 53 hidden P k f vs s replies t arrays Select Run (tier0 53) eq_refl)
    (call_control_preserved (W 56) hidden P k f vs s replies t generation Select Run)).
Qed.
Lemma away m a i v : arr a <> 53%nat ->
  words (set64 m a i v) (tier0 53) = words m (tier0 53).
Proof.
  intro Different. cbn [set64 words].
  assert (Eq : tierEq (tier0 53) a = false).
  { change (Nat.eqb 53 (arr a) && Bool.eqb false (hi a) = false).
    assert (Other : Nat.eqb 53 (arr a) = false) by (apply Nat.eqb_neq;congruence).
    rewrite Other. reflexivity. }
  rewrite Eq. reflexivity.
Qed.
Lemma plain s a i e j v :
  safe (St64 a i e) = true -> evalE i s = Ok j ->
  Fixed (heap s) (set64 (heap s) (tier0 a) j v).
Proof.
  intros Safe Index. apply andb_true_iff in Safe as [Array Control].
  apply negb_true_iff in Array. apply Nat.eqb_neq in Array.
  split;[apply away;exact Array|].
  apply orb_true_iff in Control as [Other|Offset].
  - apply negb_true_iff in Other. apply Nat.eqb_neq in Other.
    apply read_word_set64_other. intro Eq. apply (f_equal arr) in Eq. cbn [tier0 arr] in Eq. congruence.
  - destruct (Nat.eq_dec a 1) as [Eq|Other].
    + subst a. apply read_word_set64_index. exact (control_cell_index_safe _ _ _ _ Offset Index).
    + apply read_word_set64_other. intro Eq. apply (f_equal arr) in Eq. cbn [tier0 arr] in Eq. congruence.
Qed.
Lemma packed m a u i e t j v :
  safe (St32T a u i e) = true -> Fixed m (set32 m (tierA a t) j v).
Proof.
  intro Safe. apply negb_true_iff in Safe. apply orb_false_iff in Safe as [Array Control].
  apply Nat.eqb_neq in Array. apply Nat.eqb_neq in Control. unfold set32.
  split;[apply away;exact Array|]. apply read_word_set64_other.
  intro Eq. apply (f_equal arr) in Eq. cbn [tierA tier0 arr] in Eq. congruence.
Qed.
End AguaLPendingMemoSortFrame.
Print Assumptions AguaLPendingMemoSortFrame.checked AguaLPendingMemoSortFrame.hidden_frame.
