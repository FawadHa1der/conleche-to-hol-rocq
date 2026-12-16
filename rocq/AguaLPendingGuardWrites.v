(** A single finite-array and control footprint check for the four
    successful guard traversals. The error-reporting path is absent
    because a successful guard cannot have executed that path. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLEnvPromoteCv
  AguaLWordStoreFrame AguaLWordStoreCalls AguaLProtectedControlCell AguaLProtectedControlIndex
  AguaLArenaMemoLayout AguaLArenaMemoClearCode AguaLPendingGuardCalls AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLEnvPromoteCv
  AguaLWordStoreFrame AguaLWordStoreCalls AguaLProtectedControlCell AguaLProtectedControlIndex
  AguaLArenaMemoLayout AguaLArenaMemoClearCode AguaLPendingGuardCalls.
Open Scope string_scope.
Open Scope nat_scope.
Unset Implicit Arguments.
Module AguaLPendingGuardWrites.

Definition calls name := existsb (String.eqb name)
  ["ab_fvb";"alpd_go";"alpd_ls";"apd_clear";"apd_find";"apd_put";
   "bb_go";"bb_memo";"bb_node";"bm_clear";"bm_find";"bm_put";
   "bvar_b";"cr_leaf";"cr_lit_pins";"crf_go";"crm_clear";"crm_find";"crm_put";
   "der_b";"der_bv";"e_view";"env_find";"env_ix";"env_row_get";"fm_clear";
   "fm_find";"fm_put";"fr_go";"fr_memo";"fr_node";"is_str_lit";"ls_node";
   "lv_apd";"lv_mem";"lv_node";"pin_at";"pin_found"].

Definition arrays := [1;24;48;151;155].
Definition controls := [W 24;W 25;W 46;W 47;W 152;W 153;W 158;W 159].
Definition changed x := existsb (X64Words.eqb x) controls.

(** Refine the word-array effect check by a finite list of allowed
    constant control addresses. The existing control-cell theorem
    then applies to all protected addresses simultaneously. *)
Fixpoint footprint c :=
  match c with
  | St64 a i _ => existsb (Nat.eqb a) arrays &&
      (negb (Nat.eqb a 1) || match i with Const x => changed x | _ => false end)
  | Seq a b | Ite _ a b => footprint a && footprint b
  | While _ a => footprint a
  | Call _ name _ => calls name
  | Skip | Assign _ _ | Break | Return _ | Stop _ | Scan8 _ _ _ _ _ => true
  | _ => false
  end.
Definition check (p : program) := forallb
  (fun entry => negb (calls (fst entry)) || footprint (body (snd entry))) p.
Lemma checked : check AguaCheckerSourceProgram = true.
Proof. vm_compute; reflexivity. Qed.

Lemma closed p : check p = true ->
  forall name fd, calls name = true -> lookup p name = Some fd -> footprint (body fd) = true.
Proof.
  induction p as [|[key decl] rest IH]; intros Program name fd Allowed Find; [discriminate|].
  cbn [check forallb fst snd] in Program. apply andb_true_iff in Program as [Head Tail].
  cbn [lookup] in Find. destruct (String.eqb name key) eqn:Same.
  - apply String.eqb_eq in Same. subst name. injection Find as Eq. subst fd.
    rewrite Allowed in Head. exact Head.
  - exact (IH Tail _ _ Allowed Find).
Qed.

Lemma array_check c :
  footprint c = true -> wordStoreSafeb arrays calls c = true.
Proof.
  induction c; cbn [footprint wordStoreSafeb]; intro Safe;
    try discriminate; try exact Safe; try solve [apply IHc; exact Safe].
  - exact (proj1 (proj1 (andb_true_iff _ _) Safe)).
  - apply andb_true_iff in Safe as [A B]. apply andb_true_iff.
    exact (conj (IHc1 A) (IHc2 B)).
  - apply andb_true_iff in Safe as [A B]. apply andb_true_iff.
    exact (conj (IHc1 A) (IHc2 B)).
Qed.

Lemma protected_index address x :
  changed address = false -> changed x = true ->
  negb (X64Words.eqb x address) = true.
Proof.
  intros Outside Inside. apply negb_true_iff. apply X64Words.eqb_false.
  intro Same. subst x. rewrite Outside in Inside. discriminate.
Qed.

Lemma safe_index address i :
  changed address = false ->
  (match i with Const x => changed x | _ => false end) = true ->
  controlCellIndexSafe address i = true.
Proof.
  intros Outside Inside. destruct i; try discriminate.
  cbn [controlCellIndexSafe]. apply protected_index; assumption.
Qed.

Lemma control_check address c :
  changed address = false -> footprint c = true -> controlSafeb address calls c = true.
Proof.
  intro Outside. induction c; cbn [footprint controlSafeb]; intro Safe;
    try discriminate; try exact Safe; try solve [apply IHc; exact Safe].
  - apply andb_true_iff in Safe as [_ Index]. apply orb_true_iff in Index as [Other|At].
    + rewrite Other. reflexivity.
    + apply orb_true_iff. right. exact (safe_index _ _ Outside At).
  - apply andb_true_iff in Safe as [A B]. apply andb_true_iff.
    exact (conj (IHc1 A) (IHc2 B)).
  - apply andb_true_iff in Safe as [A B]. apply andb_true_iff.
    exact (conj (IHc1 A) (IHc2 B)).
Qed.

Definition Frame m t :=
  WordStoreFrame arrays m t /\
  forall address, changed address = false ->
    readWord t (tier0 1) address = readWord m (tier0 1) address.

Local Opaque AguaCheckerSourceProgram invoke run W U add set64 readWord.

Lemma effect fuel name args m replies t :
  calls name = true ->
  run AguaCheckerSourceProgram fuel name args m = Ok (replies,t) -> Frame m t.
Proof.
  intros Allowed Call. pose proof (from_run _ _ _ _ _ _ Call) as Run.
  split.
  - assert (OK : WordStoreClosed arrays calls AguaCheckerSourceProgram).
    { intros f fd Safe Lookup. apply array_check. exact (closed _ checked _ _ Safe Lookup). }
    exact (word_store_call arrays calls AguaCheckerSourceProgram fuel name args
      (State m (localsInit [])) replies (State t (localsInit [])) OK Allowed Run).
  - intros address Outside.
    assert (OK : ControlClosed address calls AguaCheckerSourceProgram).
    { intros f fd Safe Lookup. apply control_check; [exact Outside|].
      exact (closed _ checked _ _ Safe Lookup). }
    exact (call_control_preserved address calls _ _ _ _ _ _ _ OK Allowed Run).
Qed.

Lemma trans m r t : Frame m r -> Frame r t -> Frame m t.
Proof.
  intros [F A] [G B]. split; [exact (word_store_trans _ _ _ _ F G)|].
  intros i Outside. rewrite (B _ Outside). exact (A _ Outside).
Qed.

Lemma control m i w : changed i = true -> Frame m (set64 m (tier0 1) i w).
Proof.
  intro Inside. split; [apply word_store_write; left; reflexivity|].
  intros j Outside. apply read_word_set64_index.
  intro Same. subst j. rewrite Outside in Inside. discriminate.
Qed.

Lemma clear_frame schema m :
  changed (memoControl schema) = true ->
  changed (add (memoControl schema) (W 1)) = true ->
  Frame m (memoClearMemory schema m).
Proof.
  intros First Second. unfold memoClearMemory.
  eapply trans; [|apply control; exact Second]. apply control. exact First.
Qed.

Theorem loose n value m t :
  Loose n value m t -> Frame m t.
Proof.
  intros (answers & Run & Zero). exact (effect n "bvar_b" _ _ _ _ eq_refl Run).
Qed.
Theorem free n value m t :
  Free n value m t -> Frame m t.
Proof.
  intros (answers & Run & Zero). exact (effect n "ab_fvb" _ _ _ _ eq_refl Run).
Qed.
Theorem levels n off len value m t :
  Params n off len value m t -> Frame m t.
Proof.
  intros (_ & answers & Run & Yes).
  apply (trans m (memoClearMemory params m) t).
  - apply clear_frame; vm_compute; reflexivity.
  - exact (effect n "alpd_go" _ _ _ _ eq_refl Run).
Qed.
Theorem resolution n v value m t :
  Constants n v value m t -> Frame m t.
Proof.
  intros (_ & answers & Run & Yes).
  apply (trans m (memoClearMemory consts m) t).
  - apply clear_frame; vm_compute; reflexivity.
  - exact (effect n "crf_go" _ _ _ _ eq_refl Run).
Qed.

Theorem traversals n v value off len m bounded checkedHeap validated t :
  Loose n value m bounded -> Free n value bounded checkedHeap ->
  Params n off len value checkedHeap validated -> Constants n v value validated t ->
  Frame m t.
Proof.
  intros A B C D.
  exact (trans _ _ _ (loose _ _ _ _ A) (trans _ _ _ (free _ _ _ _ B)
    (trans _ _ _ (levels _ _ _ _ _ _ C) (resolution _ _ _ _ _ D)))).
Qed.
End AguaLPendingGuardWrites.
Print Assumptions AguaLPendingGuardWrites.effect.
Print Assumptions AguaLPendingGuardWrites.traversals.
