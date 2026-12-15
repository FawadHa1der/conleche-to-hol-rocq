(** The list to protect is fixed at entry to promote_new. Intermediate
    allocations may be initialized in any order, including after other calls. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLBceState AguaLArenaMemory AguaLArrayWrites
  AguaLErecProtection AguaLErecProtectionCalls AguaLErecAllocMeaning AguaLErecInitializedPool
  AguaLEnvRec AguaLEnvRecReadback AguaLEnvPromoteFrame AguaLEnvPromoteCv AguaLEnvPromoteSlice
  AguaCheckerErecAlloc AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLBceState AguaLArenaMemory AguaLArrayWrites
  AguaLErecAllocMeaning AguaLErecInitializedPool AguaLEnvRec AguaLEnvRecReadback
  AguaLErecProtection AguaLErecProtectionCalls.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLEnvPromoteKeep.

Definition Keep (old : list word) (m : mem) := PoolSmall m /\ ArrExt old (active m).
Definition Room (old : list word) (d : word) (len : Z) :=
  Z.of_nat (List.length old) <= U d /\ U d + len < wordModulus.

Definition stable name := AguaLEnvPromoteFrame.allowed name ||
  existsb (String.eqb name)
    ["env_erase";"env_ix";"env_row_set";"erase_installed";"erase_installed_tables";
     "erec_rd1";"erec_rd2";"erec_rd3";"erec_rd4";"erec_rd5";"index_promoted";
     "index_promoted_tables";"pe_at";"pl_at";"pn_at";"tbl_at";"tbl_cnt";"tbl_ix";
     "tbl_put";"tbl_row_set"].

Lemma stable_closed : programCheck stable AguaCheckerSourceProgram = true.
Proof. vm_compute; reflexivity. Qed.

Local Opaque U W add AguaCheckerSourceProgram exec invoke.

Lemma ext_length a b : ArrExt a b -> (List.length a <= List.length b)%nat.
Proof.
  intro Ext. apply Nat.le_ngt. intro Short.
  assert (Have : nth_error a (List.length b) <> None) by (apply nth_error_Some; exact Short).
  destruct (nth_error a (List.length b)) as [v|] eqn:At; [|contradiction].
  pose proof (Ext _ _ At) as Read.
  assert (No : nth_error b (List.length b) = None) by (apply nth_error_None; lia).
  rewrite No in Read. discriminate.
Qed.

Lemma offset old d n k r :
  Room old d n -> 0 <= k -> 0 <= r -> k + r <= n -> Room old (add d (W k)) r.
Proof.
  unfold Room. intros [Lower Upper] K R Size.
  rewrite add_unsigned, U_W, (Z.mod_small k wordModulus) by lia.
  rewrite Z.mod_small by lia. lia.
Qed.

Lemma write old m d w :
  Keep old m -> Z.of_nat (List.length old) <= U d -> Keep old (set64 m (tier0 136) d w).
Proof.
  intros [Small Ext] Lower. split.
  - unfold PoolSmall. rewrite size_set64. exact Small.
  - intros i v At. pose proof (Ext _ _ At) as Read.
    assert (Inside : (i < List.length old)%nat) by (apply nth_error_Some; rewrite At; discriminate).
    unfold active in Read |- *. rewrite read_word_set64_other by discriminate.
    rewrite nth_error_firstn in Read |- *.
    assert (Eq : words (set64 m (tier0 136) d w) (tier0 136) =
                 setZ (words m (tier0 136)) (U d) w) by reflexivity.
    rewrite Eq, setZ_nonnegative by exact (proj1 (U_range d)).
    rewrite nth_setAt, (proj2 (Nat.eqb_neq i (Z.to_nat (U d))) ltac:(lia)).
    exact Read.
Qed.

Lemma grow old fuel name args s values t :
  Keep old (heap s) ->
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel) name args s = Ok (values,t) ->
  ArrExt (active (heap s)) (active (heap t)) -> Keep old (heap t).
Proof.
  intros [Small Ext] Run Next. split.
  - eapply call_pool; [exact Run|exact Small].
  - intros i v At. exact (Next _ _ (Ext _ _ At)).
Qed.

Lemma alloc old fuel size s values t :
  Keep old (heap s) ->
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel) "erec_alloc" [size] s = Ok (values,t) ->
  Keep old (heap t) /\ Room old (hd (W 0) values) (U size).
Proof.
  intros Prior Run.
  destruct (checker_erec_alloc_meaning _ _ _ _ _ (proj1 Prior) Run)
    as [_ (base & Values & Base & _ & Capacity & Top & Pool & _)].
  subst values. pose proof (U_range size). pose proof (U_range base).
  split.
  - eapply grow; [exact Prior|exact Run|].
    eapply AguaLEnvRecReadback.extend; [exact Base|lia|lia|rewrite Pool; lia|].
    intros query Earlier. unfold readWord. rewrite Pool. reflexivity.
  - pose proof (ext_length _ _ (proj2 Prior)) as N.
    unfold active in N. rewrite firstn_length, <- Base in N.
    pose proof (proj1 Prior) as Small. unfold PoolSmall in Small. cbn [hd]. split; lia.
Qed.

Lemma preserved old fuel name args s values t :
  stable name = true -> Keep old (heap s) ->
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel) name args s = Ok (values,t) ->
  Keep old (heap t).
Proof.
  intros Member Prior Run.
  destruct (protected_call stable AguaCheckerSourceProgram fuel name args s values t
    (checked_closed _ _ stable_closed) Member Run) as [Words Top].
  eapply grow; [exact Prior|exact Run|].
  unfold active. rewrite Words, Top. intros i v At. exact At.
Qed.

Lemma slice old fuel tag f o len s values t :
  Keep old (heap s) ->
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel)
    "promote_slice" [tag;f;o;len] s = Ok (values,t) -> Keep old (heap t).
Proof.
  intros K Run. eapply grow; [exact K|exact Run|].
  exact (proj1 (AguaLEnvPromoteSlice.invocation _ _ _ _ _ _ _ _ (proj1 K) Run)).
Qed.

Lemma cv_keep old fuel f p s values t :
  Keep old (heap s) ->
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel)
    "promote_cv" [f;p] s = Ok (values,t) -> Keep old (heap t).
Proof.
  intros K Run. eapply grow; [exact K|exact Run|].
  exact (proj1 (AguaLEnvPromoteCv.typed _ _ _ _ _ _ (proj1 K) Run)).
Qed.

End AguaLEnvPromoteKeep.
