(** Every reached reserve in pls_arm happens in scratch mode.
    The backward cone stops at install_step. Within it each prefix
    leading to a further relevant operation preserves the tier.
    In is_none and is_some scratch_drop occurs only before a return. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLBceState AguaLArenaMemory
  AguaLProtectedControlCell AguaLPendingLqPath AguaLPendingSliceTrace
  AguaLPendingSliceCursor AguaLPendingGraphBoundary AguaLAbiLayout
  AguaLPendingSliceHandoff AguaLPendingSliceScratch AguaLPendingScratchPool
  AguaLPendingSlicePoolTier AguaLPendingTempListAfterTier
  AguaCheckerSourceProgram AguaCheckerSourcePart025 AguaLPendingSliceCapacity
  AguaLPendingTempListAfterHigh AguaLPendingTempListAfterPiTier.
Import ListNotations X64Words AguaL AguaLBceState AguaLArenaMemory
  AguaLProtectedControlCell AguaLPendingLqPath AguaLPendingSliceTrace AguaLPendingSliceCursor
  AguaLAbiLayout AguaLPendingSliceHandoff AguaLPendingSliceCapacity AguaLPendingTempListAfterPiTier.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingTempListAfterPiHigh.
Local Notation P := AguaCheckerSourceProgram.
Local Notation tag := AguaLPendingSlicePoolTier.tag.
Definition outside name := negb (existsb (String.eqb name)
  ["caps_parts";"is_none";"is_some";"pci_ctor";
   "pci_defn";"pci_ind";"pci_plain";"pci_rec";
   "pe_app";"pe_arm";"pe_at";"pe_const";
   "pe_forall";"pe_lam";"pe_let";"pe_proj";
   "pls_arm";"proj_a";"proj_b";"promote_caps";
   "promote_ci";"promote_ci_list";"promote_cv";"promote_e";
   "promote_e_list";"promote_fire";"promote_l_pool";"promote_ls";"promote_new";
   "promote_new_consts";"promote_new_tables";"promote_proj_table";"promote_proj_tables";
   "promote_rule";"promote_rules";"promote_slice";"promote_vg";
   "ps_at"]).
Fixpoint independent c :=
  match c with
  | Seq a b | Ite _ a b => independent a && independent b
  | While _ a => independent a
  | Call _ f _ => outside f
  | _ => true
  end.
Definition checked (p : program) := forallb (fun d =>
  negb (outside (fst d)) || String.eqb (fst d) "install_step" ||
  independent (body (snd d))) p.
Lemma check : checked P = true.
Proof. vm_compute. reflexivity. Qed.
Lemma root : outside "check_a" = true.
Proof. vm_compute. reflexivity. Qed.
Lemma found p : checked p = true -> forall f fd,
  lookup p f = Some fd -> outside f = true -> String.eqb f "install_step" = false ->
  independent (body fd) = true.
Proof.
  induction p as [|[name code] rest IH]; intros Check f fd Find Above Other; [discriminate|].
  cbn [checked forallb fst snd] in Check. apply andb_true_iff in Check as [Head Tail].
  cbn [lookup] in Find. destruct (String.eqb f name) eqn:Eqn.
  - apply String.eqb_eq in Eqn. subst name. injection Find as Eq. subst fd.
    rewrite Above,Other in Head. exact Head.
  - exact (IH Tail _ _ Find Above Other).
Qed.

Lemma specific : outside "pls_arm" = false.
Proof. vm_compute. reflexivity. Qed.
Lemma loop_target : outside "promote_l_pool" = false.
Proof. vm_compute. reflexivity. Qed.
Fixpoint ordered c := match c with
  | Seq a b => ordered a && ordered b &&
      (clean a || match b with Return _ => true | _ => false end)
  | Ite _ a b => ordered a && ordered b
  | While _ _ => false
  | _ => true
  end.
Definition valid (p:program) := forallb (fun d =>
  outside (fst d) || (negb (isolated (fst d)) && ordered (body (snd d)))) p.
Lemma verify : valid P = true.
Proof. vm_compute. reflexivity. Qed.
Lemma selected p : valid p = true -> forall f fd,
  lookup p f = Some fd -> outside f = false ->
  isolated f = false /\ ordered (body fd) = true.
Proof.
  induction p as [|[name code] rest IH]; intros Check f fd Find Inside; [discriminate|].
  cbn [valid forallb fst snd] in Check. apply andb_true_iff in Check as [Head Tail].
  cbn [lookup] in Find. destruct (String.eqb f name) eqn:Eqn.
  - apply String.eqb_eq in Eqn. subst name. injection Find as Eq. subst fd.
    rewrite Inside in Head. cbn [orb] in Head. apply andb_true_iff in Head as [A B].
    apply negb_true_iff in A. exact (conj A B).
  - exact (IH Tail _ _ Find Inside).
Qed.
Lemma setup_calls :
  outside "tbl_cnt" = true /\ outside "flush_caches" = true /\
  outside "scratch_enter" = true /\ outside "install_step_go" = true /\
  clean (Call [3%nat;4%nat;5%nat] "install_step_go" [Var 0;Var 1]) = true.
Proof. vm_compute. repeat split. Qed.
Local Opaque AguaCheckerSourceProgram abiFuelM W U exec invoke outside.
Section Actual.
Variables input pins : list X64Words.byte.
Local Notation At := (site abiFuelM (loaded input pins)).
Fixpoint Route owner k c s {struct c} : Prop :=
  match c with
  | Seq a b => Route owner k a s /\ forall mid,
      step P (exec P k) a s = Ok (Normal,mid) ->
      At owner (Datatypes.S k) a s -> Route owner k b mid
  | Ite _ a b => Route owner k a s /\ Route owner k b s
  | While _ a => outside owner = true /\ independent a = true
  | Call _ f _ => outside f = true \/ tag s = W 1
  | St64 _ _ _ => owner = "pls_arm" -> tag s = W 1
  | _ => True
  end.
Lemma unrelated owner k c s : outside owner = true ->
  independent c = true -> Route owner k c s.
Proof.
  intro Above. revert s. induction c as [|x e|a i e|a i e|a IHa b IHb|cond a IHa b IHb|cond a IH|
    |es|ys f args|e|g e|a t i e|d i src r n|d i src r n|x src i e classes|a t i e];
    intros s Good; cbn [independent] in Good; cbn [Route]; try exact I.
  - intro Pick. subst owner. rewrite specific in Above. discriminate.
  - apply andb_true_iff in Good as [A B]. split; [exact (IHa s A)|].
    intros t _ _. exact (IHb t B).
  - apply andb_true_iff in Good as [A B]. exact (conj (IHa s A) (IHb s B)).
  - exact (conj Above Good).
  - left. exact Good.
Qed.
Lemma clean_prefix owner k c s t :
  isolated owner = false -> clean c = true -> tag s = W 1 ->
  step P (exec P k) c s = Ok (Normal,t) ->
  At owner (Datatypes.S k) c s -> tag t = W 1.
Proof.
  intros Where Good Open Run Path. rewrite <- exec_unroll in Run.
  exact (eq_trans (AguaLPendingTempListAfterPiTier.sound input pins _ c owner s Normal t
     Path Where Good Run) Open).
Qed.
Lemma walk owner k c s : isolated owner = false ->
  ordered c = true -> tag s = W 1 -> Route owner k c s.
Proof.
  intro Where. revert s. induction c as [|x e|a i e|a i e|a IHa b IHb|cond a IHa b IHb|cond a IH|
    |es|ys f args|e|g e|a t i e|d i src r n|d i src r n|x src i e classes|a t i e];
    intros s Good Open; cbn [ordered] in Good; cbn [Route]; try exact I; try discriminate Good.
  - intro. exact Open.
  - apply andb_true_iff in Good as [AB Before]. apply andb_true_iff in AB as [A B].
    split;[exact (IHa s A Open)|]. intros mid Run Path. apply orb_true_iff in Before as [Keep|Tail].
    + exact (IHb mid B (clean_prefix _ _ _ _ _ Where Keep Open Run Path)).
    + destruct b;try discriminate Tail. exact I.
  - apply andb_true_iff in Good as [A B]. exact (conj (IHa s A Open) (IHb s B Open)).
  - right. exact Open.
Qed.
Lemma entry f fd k s :
  lookup P f = Some fd -> outside f = true -> Route f k (body fd) s.
Proof.
  intros Find Above. destruct (String.eqb f "install_step") eqn:Special.
  - apply String.eqb_eq in Special. subst f.
    rewrite AguaLPendingSliceScratch.setup in Find. injection Find as Eq. subst fd.
    destruct setup_calls as (Count & Flush & Enter & Go & Good).
    cbn [body AguaCheckerSourceFn0804].
    split; [left;exact Count|]. intros counted _ _.
    split; [left;exact Flush|]. intros flushed _ _.
    split; [left;exact Enter|]. intros opened Scratch _.
    split; [left;exact Go|]. intros checkedState Run Path.
    pose proof (clean_prefix "install_step" _ _ _ _ eq_refl Good
      (AguaLPendingTempListAfterHigh.opening _ _ _ Scratch) Run Path) as Open.
    split;[split;right;exact Open|]. intros last _ _. exact I.
  - exact (unrelated _ _ _ _ Above (found _ check _ _ Find Above Special)).
Qed.
Theorem reached owner k c s : At owner k c s ->
  match k with O => True | Datatypes.S j => Route owner j c s end.
Proof.
  intro Path. unfold site in Path. induction Path as
    [fd Lookup
    |owner k c d s Parent IH
    |owner k c d s mid Parent IH Prefix
    |owner k test c d s b Parent IH Test
    |owner k test c s Parent IH Test
    |owner k test c s mid Parent IH Test Prefix
    |owner k outputs name args s values fd Parent IH Args Lookup].
  - destruct abiFuelM as [|j];[exact I|].
    exact (entry _ _ _ _ Lookup root).
  - exact (proj1 IH).
  - exact (proj2 IH mid Prefix (@First _ _ _ _ _ _ _ _ _ Parent)).
  - destruct b;[exact (proj1 IH)|exact (proj2 IH)].
  - exact (unrelated _ _ _ _ (proj1 IH) (proj2 IH)).
  - destruct k;[exact I|exact IH].
  - destruct k as [|j]; [exact I|]. destruct (outside name) eqn:Above.
    + exact (entry _ _ _ _ Lookup Above).
    + destruct IH as [Other|Open];[rewrite Above in Other;discriminate|].
      destruct (selected _ verify _ _ Lookup Above) as [Where Good].
      exact (walk _ _ _ _ Where Good Open).
Qed.
Theorem high k a i e s : At "pls_arm" (Datatypes.S k) (St64 a i e) s -> tag s = W 1.
Proof. intro Path. exact (reached _ _ _ _ Path eq_refl). Qed.
Theorem before k outputs args s :
  At "pls_arm" (Datatypes.S k) (Call outputs "promote_l_pool" args) s ->
  tag s = W 1.
Proof.
  intro Path. destruct (reached _ _ _ _ Path) as [Other|Open];[|exact Open].
  rewrite loop_target in Other. discriminate.
Qed.
End Actual.
End AguaLPendingTempListAfterPiHigh.
Print Assumptions AguaLPendingTempListAfterPiHigh.verify
  AguaLPendingTempListAfterPiHigh.high
  AguaLPendingTempListAfterPiHigh.before.
