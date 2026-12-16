(** The raw level comparison can allocate temporary levels but it
    touches neither the two-key memo table nor its generation counter.
    One closed call graph checks both facts. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory
  AguaLArenaMemoLayout AguaLArenaProtectedMemos
  AguaLProtectedArray AguaLProtectedControlCell AguaLEnvPromoteCv
  AguaLHoistFrame AguaLAllocationFrame AguaLWordStoreFrame
  AguaLPendingLevelMemo AguaLPendingGuardFrame AguaLPendingGuardEpoch
  AguaLPendingGuardWrites AguaLPendingLqSlots AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLArenaMemory
  AguaLArenaMemoLayout AguaLArenaProtectedMemos
  AguaLProtectedArray AguaLProtectedControlCell AguaLEnvPromoteCv
  AguaLHoistFrame AguaLAllocationFrame AguaLWordStoreFrame
  AguaLPendingLevelMemo AguaLPendingGuardEpoch AguaLPendingGuardWrites
  AguaLPendingLqSlots.
Open Scope string_scope.
Open Scope nat_scope.
Unset Implicit Arguments.
Module AguaLPendingLqFrame.

Definition raw name := existsb (String.eqb name)
  ["lh_mk";"lv_cases";"lv_cases_at";"lv_comb";"lv_dist1";"lv_dist2";
   "lv_eq";"lv_equiv";"lv_imax";"lv_imax_l";"lv_imax_r";"lv_leq";
   "lv_node";"lv_rest";"lv_simp";"lv_subsimp";"lv_subst";"lvl_eq"].

Definition check (p : program) := forallb
  (fun e => negb (raw (fst e)) ||
    (arraySafeb 105 raw (body (snd e)) &&
     controlSafeb (W 116) raw (body (snd e)))) p.
Lemma checked : check AguaCheckerSourceProgram = true.
Proof. vm_compute; reflexivity. Qed.

Lemma closed p :
  check p = true -> forall name fd, raw name = true -> lookup p name = Some fd ->
  arraySafeb 105 raw (body fd) = true /\ controlSafeb (W 116) raw (body fd) = true.
Proof.
  induction p as [|[key decl] rest IH]; intros Program name fd Allowed Find; [discriminate|].
  cbn [check forallb fst snd] in Program. apply andb_true_iff in Program as [Head Tail].
  cbn [lookup] in Find. destruct (String.eqb name key) eqn:Same.
  - apply String.eqb_eq in Same. subst name. injection Find as E. subst fd.
    rewrite Allowed in Head. cbn [negb orb] in Head. exact (proj1 (andb_true_iff _ _) Head).
  - exact (IH Tail name fd Allowed Find).
Qed.

Local Opaque AguaCheckerSourceProgram exec invoke run W U add mul.

Theorem framed m names levels z t :
  MemoFrame schema m t -> Valid m names levels z -> Valid t names levels z.
Proof.
  intros F [Region All]. split.
  - exact (memo_frame_region _ _ _ F Region).
  - destruct (memo_frame_header _ _ _ F) as (Stamp & Base & Count & _).
    rewrite Stamp,Base,Count. intros j Inside Live.
    destruct (memo_frame_entries _ _ _ F j) as (S & K1 & K2 & V).
    rewrite S in Live. rewrite K1,K2,V. exact (All j Inside Live).
Qed.

Theorem comparison k x y m answers t :
  run AguaCheckerSourceProgram k "lvl_eq" [x;y] m = Ok (answers,t) ->
  MemoFrame schema m t.
Proof.
  intros Call. pose proof (from_run _ _ _ _ _ _ Call) as Run.
  assert (A : ArrayClosed 105 raw AguaCheckerSourceProgram).
  { intros name fd Yes Read. exact (proj1 (closed _ checked name fd Yes Read)). }
  assert (C : ControlClosed (W 116) raw AguaCheckerSourceProgram).
  { intros name fd Yes Read. exact (proj2 (closed _ checked name fd Yes Read)). }
  split.
  - exact (call_array_preserved 105 raw _ k "lvl_eq" _ _ _ _ A eq_refl Run
      (tier0 105) eq_refl).
  - split.
    + exact (call_control_preserved (W 116) raw _ k "lvl_eq" _ _ _ _ C eq_refl Run).
    + exact (hoist_frame_sizes _ _
        (AguaLPendingGuardFrame.preserved k "lvl_eq" _ _ _ _ eq_refl Call) (tier0 1)).
Qed.

Theorem suffix compared loaded t :
  AllocationFrame compared loaded -> Frame loaded t -> MemoFrame schema compared t.
Proof.
  intros Alloc Traversals.
  destruct (unchanged _ _ _ Alloc Traversals) as (Array & Stamp & _).
  split; [exact Array|]. split; [exact Stamp|].
  rewrite (word_store_sizes _ _ _ (proj1 Traversals) (tier0 1)).
  exact (hoist_frame_sizes _ _ (allocation_hoist _ _ Alloc) (tier0 1)).
Qed.
End AguaLPendingLqFrame.
Print Assumptions
  AguaLPendingLqFrame.checked
  AguaLPendingLqFrame.framed
  AguaLPendingLqFrame.comparison
  AguaLPendingLqFrame.suffix.
