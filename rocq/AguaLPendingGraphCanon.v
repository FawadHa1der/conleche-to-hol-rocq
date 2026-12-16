(** Canonical comparison can allocate anonymous and numeric names. Its
    actual calls preserve every existing graph view, without any semantic
    premise on the numeric argument, the ROM contents or the pool. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLHoistFrame AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLFrontIdGet
  AguaLArenaNameGraph AguaLArenaNamePhysical AguaLArenaNameStores AguaLArenaNameGraphExtension
  AguaLArenaNameGraphAppend AguaLArenaNumberFreshDenotation AguaLArenaNumberCallStores
  AguaLArenaNameLevelInvariant AguaLArenaLevelStores AguaLArenaLevelPhysical
  AguaLArenaAnonCallAllDenotation AguaLArenaNameStorePost
  AguaLPendingLqPath AguaLPendingGraphState AguaLPendingPinPushes AguaLPendingPinTargets
  AguaLPendingPinEffects AguaLPendingPinGuarded AguaLPendingPinAnon AguaLPendingPinNumber
  AguaLPendingGraphPath AguaCheckerNullaryPush AguaCheckerNumberPush AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLHoistFrame AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLFrontIdGet
  AguaLArenaNameGraph AguaLArenaNamePhysical AguaLArenaNameStores AguaLArenaNameGraphExtension
  AguaLArenaNameGraphAppend AguaLArenaNumberFreshDenotation AguaLArenaNumberCallStores
  AguaLArenaNameLevelInvariant AguaLArenaLevelStores AguaLArenaLevelPhysical
  AguaLArenaAnonCallAllDenotation AguaLArenaNameStorePost
  AguaLPendingLqPath AguaLPendingGraphState AguaLPendingPinPushes AguaLPendingPinTargets
  AguaLPendingGraphPath.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingGraphCanon.
Local Notation P := AguaCheckerSourceProgram.
Module A := AguaLPendingPinAnon.
Module NumberSites := AguaLPendingPinNumber.
Module G := AguaLPendingPinGuarded.

Definition canonOrdinary name := existsb (String.eqb name)
  (match String.length name with
   | 4%nat => ["b_eq"]
   | 6%nat => ["cv_lps";"e_view"]
   | 7%nat => ["er_copy";"hint_eq";"iw_copy";"ls_node";
       "lv_node";"sl_cons";"sl_find";"sl_getd";
       "view_ls"]
   | 8%nat => ["er_sl_at";"er_sl_eq";"er_to_iw";"iw_alloc"]
   | 9%nat => ["canon_ctx";"nnum_find";"pool_copy";"rule_eq_a";
       "rule_eq_b"]
   | 10%nat => ["nanon_find"]
   | 11%nat => ["canon_names";"ci_canon_eq";"cv_canon_eq";"intern_nnum"]
   | 12%nat => ["ci_canon_rec";"intern_nanon"]
   | 13%nat => ["canon_eq_list";"canon_expr_eq";"ci_canon_defn"]
   | 14%nat => ["canon_level_eq";"canon_name_map";"canon_names_go";"canon_rules_eq"]
   | 15%nat => ["canon_levels_eq";"rule_eq_but_rhs"]
   | 19%nat => ["canon_level_list_eq"]
   | _ => [] end).
Definition canon := Domain canonOrdinary
  (fun f es => (String.eqb f "nanon_push" || String.eqb f "nnum_push") &&
               AguaLPendingPinEffects.persistent es) AguaLPendingPinEffects.scratch.
Lemma canon_checked : check canon P = true.
Proof. vm_compute. reflexivity. Qed.

Local Opaque AguaCheckerSourceProgram invoke exec W U.

(** Existing body certificates are syntax local. Reuse them at arbitrary
    roots, including canon_eq_list inside the declaration guard. *)
Lemma guarded root fuel actual initial owner n c s :
  Reach root fuel actual initial owner n c s ->
  A.AtFuel n c s /\ G.AtFuel NumberSites.Guard "nnum_push" n c s.
Proof.
  intro Path. induction Path as
    [fd Lookup|owner k a b s Path IH|owner k a b s mid Path IH Prefix
    |owner k test a b s value Path IH Cond|owner k test a s Path IH Cond
    |owner k test a s mid Path IH Cond Body
    |owner k outputs f args s values fd Path IH Args Lookup].
  - destruct fuel as [|k]; [exact (conj I I)|].
    exact (conj (A.bodies root fd k initial actual Lookup)
      (NumberSites.bodies root fd k initial actual Lookup)).
  - exact (conj (proj1 (proj1 IH)) (proj1 (proj2 IH))).
  - exact (conj (proj2 (proj1 IH) mid Prefix) (proj2 (proj2 IH) mid Prefix)).
  - destruct value.
    + exact (conj (proj1 (proj1 IH)) (proj1 (proj2 IH))).
    + exact (conj (proj2 (proj1 IH)) (proj2 (proj2 IH))).
  - exact (conj (A.usual k a s (proj1 IH))
      (G.usual NumberSites.Guard "nnum_push" NumberSites.other k a s (proj2 IH))).
  - destruct k; [exact (conj I I)|exact IH].
  - destruct k as [|j]; [exact (conj I I)|].
    exact (conj (A.bodies f fd j (heap s) values Lookup)
      (NumberSites.bodies f fd j (heap s) values Lookup)).
Qed.

Section Root.
Variable root : string.
Variable fuel : nat.
Variable actual : list word.
Variable initial : mem.
Local Notation site := (Reach root fuel actual initial).

Lemma anonymous owner k outputs args s tail replies t y :
  site owner (Datatypes.S k) (Call outputs "nanon_push" args) s ->
  evalArgs args s = Ok (W 0 :: tail) ->
  invoke P (exec P k) "nanon_push" (W 0 :: tail) s = Ok (replies,t) ->
  Observed y (heap s) -> Closed y -> Target CAnon y (heap t).
Proof.
  intros Path Args Run [Before _] Off.
  destruct (proj1 (guarded _ _ _ _ _ _ _ _ Path) _ Args eq_refl tail eq_refl)
    as (j & d & Same & Probe). subst tail.
  pose proof (invariant_names _ _ _ Before) as Names.
  assert (Mode : nameScratchOpen (ng y) = false).
  { rewrite <- (proj1 (proj1 Names)).
    rewrite (proj1 (level_stores_observed _ _ (invariant_levels _ _ _ Before))). exact Off. }
  destruct (anon_call_all_denotes_persistent (ng y) P "nanon_push" k checker_nanon_push_growth
    s j d replies t Names Mode Probe checker_nanon_push_lookup Run)
    as (_ & _ & graph & Extend & Stores & _).
  exists graph. exact (conj Stores Extend).
Qed.

Lemma number owner k outputs args s tail replies t y :
  site owner (Datatypes.S k) (Call outputs "nnum_push" args) s ->
  evalArgs args s = Ok (W 0 :: tail) ->
  invoke P (exec P k) "nnum_push" (W 0 :: tail) s = Ok (replies,t) ->
  Observed y (heap s) -> Closed y -> Target CNum y (heap t).
Proof.
  intros Path Args Run [Before _] Off.
  destruct (proj2 (guarded _ _ _ _ _ _ _ _ Path) _ Args eq_refl tail eq_refl)
    as (pre & num & j & d & Same & Probe). subst tail.
  pose proof (invariant_names _ _ _ Before) as Names.
  assert (Mode : nameScratchOpen (ng y) = false).
  { rewrite <- (proj1 (proj1 Names)).
    rewrite (proj1 (level_stores_observed _ _ (invariant_levels _ _ _ Before))). exact Off. }
  destruct (number_call_stores_persistent (ng y) P "nnum_push" k s pre num j d
    replies t (W 0) Names Mode Probe checker_nnum_push_lookup Run)
    as (_ & _ & Stores & _).
  exists (numberAfter (ng y) (heap s) false pre num (W 0)). split; [exact Stores|].
  apply name_graph_views_extend. unfold numberAfter. apply append_name_graph_extend.
Qed.

Lemma insert x y c k vs s replies t :
  Observed y (heap s) -> Closed y -> Grows x y ->
  invoke P (exec P k) (procedure c) vs s = Ok (replies,t) ->
  Target c y (heap t) -> Grown x (heap t).
Proof.
  intros Before Off Grow Call View.
  destruct (AguaLPendingPinTargets.insert c y _ _
    (AguaLPendingPinPushes.frame c _ _ _ _ _ Call) Before Off View)
    as (z & After & Close & Next).
  exists z. exact (conj After (conj Close (AguaLPendingGraphState.trans _ _ _ Grow Next))).
Qed.

Lemma pushes x : Leaves canon (Grown x) root fuel actual initial.
Proof.
  intros owner k outputs f args s vs replies t Allowed Path Args Run
    (y & Before & Off & Grow).
  change ((String.eqb f "nanon_push" || String.eqb f "nnum_push") &&
    AguaLPendingPinEffects.persistent args = true) in Allowed.
  apply andb_true_iff in Allowed as [Push Zero].
  destruct (AguaLPendingPinEffects.first_argument _ _ _ Zero Args) as [tail Same]. subst vs.
  apply orb_true_iff in Push as [Anon|Num].
  - apply String.eqb_eq in Anon. subst f.
    exact (insert x y CAnon k _ _ _ _ Before Off Grow Run
      (anonymous _ _ _ _ _ _ _ _ _ Path Args Run Before Off)).
  - apply String.eqb_eq in Num. subst f.
    exact (insert x y CNum k _ _ _ _ Before Off Grow Run
      (number _ _ _ _ _ _ _ _ _ Path Args Run Before Off)).
Qed.
End Root.

Lemma stable x m t : AguaLHoistFrame.HoistFrame m t -> Grown x m -> Grown x t.
Proof.
  intros Frame (y & Now & End & Grow).
  exists y. exact (conj (preserve _ _ _ Frame Now) (conj End Grow)).
Qed.

Lemma impossible x s test :
  Grown x (heap s) -> evalC test s = Ok true ->
  AguaLPendingPinEffects.scratch test = true -> False.
Proof.
  intros (y & [NL _] & Off & _) Test Kind.
  rewrite (AguaLPendingPinEffects.test_shape _ Kind) in Test.
  cbn [evalC evalE bind] in Test.
  destruct (ld64 (heap s) (tier0 1) (W 1)) as [v|err] eqn:Read;
    cbn [bind evalCmp] in Test; [|discriminate].
  pose proof (proj1 (level_stores_observed _ _ (invariant_levels _ _ _ NL))) as Flag.
  unfold Closed in Off. rewrite (front_id_ld64 _ _ _ _ Read),Off in Flag.
  rewrite Flag in Test. discriminate.
Qed.

Theorem comparison x fuel args s replies t :
  invoke P (exec P fuel) "canon_eq_list" args s = Ok (replies,t) ->
  Grown x (heap s) -> Grown x (heap t).
Proof.
  intros Run Before.
  exact (AguaLPendingGraphPath.call canon (Grown x) "canon_eq_list" fuel args (heap s)
    canon_checked (stable x) (impossible x) (pushes _ _ _ _ x)
    s replies t eq_refl eq_refl Before Run).
Qed.
End AguaLPendingGraphCanon.
Print Assumptions AguaLPendingGraphCanon.canon_checked AguaLPendingGraphCanon.guarded
  AguaLPendingGraphCanon.pushes AguaLPendingGraphCanon.comparison.
