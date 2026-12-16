(** The worker uses array 145 both for lambda domains and for sort
    levels. CTL[137] is the shared top. The two outer writers save and
    restore that top around the loop workers. Only their explicit bodies
    may enter a loop worker. Calls inside all four bodies remain visible. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLPendingWorkerGraphCode
  AguaLProtectedArray AguaLProtectedControlCell AguaLProtectedControlIndex
  AguaCheckerSourceProgram AguaCheckerSourcePart023 AguaCheckerSourcePart024.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLPendingWorkerGraphCode
  AguaLProtectedArray AguaLProtectedControlCell AguaLProtectedControlIndex.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingStackWriters.
Local Notation P := AguaCheckerSourceProgram.
Definition modifies f := existsb (String.eqb f)
  ["infer_forall";"infer_lam";"infer_lams";"infer_pis"].
Definition ordinaryCall f :=
  ordinary f && negb (String.eqb f "infer_lams" || String.eqb f "infer_pis").
Fixpoint safe c := match c with
  | Skip | Assign _ _ | Break | Return _ | Stop _ => true
  | St64 a i _ =>
      negb (Nat.eqb a 145) && (negb (Nat.eqb a 1) || controlCellIndexSafe (W 137) i)
  | St32T a _ _ _ => negb (Nat.eqb a 145 || Nat.eqb a 1)
  | Seq a b | Ite _ a b => safe a && safe b
  | While _ a => safe a
  | Call _ f _ => ordinaryCall f || leaf f
  | _ => false
  end.
Definition check (p:program) := forallb (fun e =>
  negb (ordinary (fst e) && negb (modifies (fst e))) || safe (body (snd e))) p.
Lemma checked : check P = true.
Proof. vm_compute. reflexivity. Qed.
Lemma arrays : ArrayClosed 145 hidden P.
Proof. apply array_program_closed. vm_compute. reflexivity. Qed.
Lemma generation : ControlClosed (W 137) hidden P.
Proof. apply control_program_closed. vm_compute. reflexivity. Qed.
Lemma closed p : check p = true -> forall f fd, lookup p f = Some fd ->
  ordinary f && negb (modifies f) = true -> safe (body fd) = true.
Proof.
  induction p as [|[key decl] rest IH];intros Program owner fd Lookup Go;[discriminate|].
  cbn [check forallb fst snd] in Program. apply andb_true_iff in Program as [Head Tail].
  cbn [lookup] in Lookup. destruct (String.eqb owner key) eqn:H.
  - apply String.eqb_eq in H. subst key. injection Lookup as Same. subst fd.
    rewrite Go in Head. exact Head.
  - exact (IH Tail owner fd Lookup Go).
Qed.
Lemma forall_code : lookup P "infer_forall" = Some AguaCheckerSourceFn0760.
Proof. reflexivity. Qed.
Lemma lam_code : lookup P "infer_lam" = Some AguaCheckerSourceFn0763.
Proof. reflexivity. Qed.
Lemma lams_code : lookup P "infer_lams" = Some AguaCheckerSourceFn0766.
Proof. reflexivity. Qed.
Lemma pis_code : lookup P "infer_pis" = Some AguaCheckerSourceFn0770.
Proof. reflexivity. Qed.

(** Conversely, all four exceptions really do contain both stores. *)
Fixpoint occurs (test : nat -> expr -> bool) c := match c with
  | Seq a b | Ite _ a b => occurs test a || occurs test b
  | While _ a => occurs test a
  | St64 a i _ => test a i
  | _ => false
  end.
Definition top_store a i := Nat.eqb a 1 &&
  match i with Const w => X64Words.eqb w (W 137) | _ => false end.
Definition slot_store (a:nat) (_:expr) := Nat.eqb a 145.
Definition both fd := occurs top_store (body fd) && occurs slot_store (body fd).
Lemma writers f : modifies f = true ->
  ordinary f = true /\ exists fd, lookup P f = Some fd /\ both fd = true.
Proof.
  unfold modifies. intro Select. apply existsb_exists in Select as [g [Names Eq]].
  apply String.eqb_eq in Eq. subst f. destruct Names as [E|[E|[E|[E|[]]]]];subst g.
  - split;[reflexivity|]. eexists;split;[exact forall_code|reflexivity].
  - split;[reflexivity|]. eexists;split;[exact lam_code|reflexivity].
  - split;[reflexivity|]. eexists;split;[exact lams_code|reflexivity].
  - split;[reflexivity|]. eexists;split;[exact pis_code|reflexivity].
Qed.
Lemma restoring f : ordinaryCall f = true -> modifies f = true ->
  f = "infer_forall" \/ f = "infer_lam".
Proof.
  intros Go Select. unfold modifies in Select.
  apply existsb_exists in Select as [g [Names Eq]]. apply String.eqb_eq in Eq.
  subst f. destruct Names as [E|[E|[E|[E|[]]]]];subst g.
  - left;reflexivity.
  - right;reflexivity.
  - discriminate Go.
  - discriminate Go.
Qed.
Definition Fixed m t := words t (tier0 145) = words m (tier0 145) /\
  readWord t (tier0 1) (W 137) = readWord m (tier0 1) (W 137).
Local Opaque AguaCheckerSourceProgram W U ld64 exec invoke run.
Lemma hidden_frame k f vs s replies t : hidden f = true ->
  invoke P (exec P k) f vs s = Ok (replies,t) -> Fixed (heap s) (heap t).
Proof.
  intros Select Run.
  exact (conj (call_array_preserved 145 hidden P k f vs s replies t arrays Select Run (tier0 145) eq_refl)
    (call_control_preserved (W 137) hidden P k f vs s replies t generation Select Run)).
Qed.
Lemma away m a i v : arr a <> 145%nat ->
  words (set64 m a i v) (tier0 145) = words m (tier0 145).
Proof.
  intro Different. cbn [set64 words].
  assert (Eq : tierEq (tier0 145) a = false).
  { change (Nat.eqb 145 (arr a) && Bool.eqb false (hi a) = false).
    assert (Other : Nat.eqb 145 (arr a) = false) by (apply Nat.eqb_neq;congruence).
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
End AguaLPendingStackWriters.
Print Assumptions AguaLPendingStackWriters.checked AguaLPendingStackWriters.writers
  AguaLPendingStackWriters.hidden_frame AguaLPendingStackWriters.plain AguaLPendingStackWriters.packed.
