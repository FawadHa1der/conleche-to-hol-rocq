(** Compose exact drive prefixes without assuming that a return PC
    lies outside the loaded code. [extend_cut] is independent of the
    descriptor table. For a cut inside the stores, [short_stores] also recovers the exact
    local trace. *)
From Stdlib Require Import Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64DeclineBytes X64SetupGuardBytes
  X64SetupTailBytes X64ExecutionBound X64NumericExecution X64MainMoves
  X64AlignedPrefix X64GuardNumericBytes X64GuardNumericRun X64GuardNumericSplit
  X64StoreNumericBytes X64StoreNumericImage.
Import X64Words X64 X64DeclineBytes X64SetupGuardBytes
  X64SetupTailBytes X64ExecutionBound X64NumericExecution X64MainMoves
  X64AlignedPrefix X64GuardNumericBytes X64GuardNumericRun X64GuardNumericSplit
  X64StoreNumericBytes X64StoreNumericImage.
Open Scope nat_scope.
Unset Implicit Arguments.
Module X64StoreNumericSplit.
Lemma append_setup_count : enterCount = 24 + storeCount.
Proof. reflexivity. Qed.

Local Opaque drive numericExecute tailExecute guardExecute storesStart Paired Aligned
  storeCount enterCount.

Definition Remaining n t mid steps final rest :=
  exists k, steps = n+k /\ drive numericExecute k t mid = Some (final,rest).

Definition InText b p := (1500476+b <= U p < 2633170+b)%Z.

Definition Cut b target n t mid steps final rest :=
  (steps < n /\ InText b target) \/ Remaining n t mid steps final rest.

Lemma extend_cut tick visit n m Q s bits t mid b target steps final rest :
  Aligned tick visit m Q s -> (forall p, visit p -> InText b p) ->
  drive numericExecute m s bits = Some (t,mid) ->
  pc final = target ->
  Cut b target n s bits steps final rest ->
  Cut b target (n+m) t mid steps final rest.
Proof.
  intros Path Inside Trace PC [[Early Here]|(k & Count & Run)].
  - left. split; [lia|exact Here].
  - destruct (aligned_split tick visit m Q s Path k bits final rest Run)
      as [[Short [At _]]|(r & u & more & Length & Prefix & _ & _ & Last)].
    + left. split; [lia|]. rewrite <- PC. exact (Inside _ At).
    + right. rewrite Trace in Prefix. injection Prefix as A B. subst u more.
      exists r. split; [lia|exact Last].
Qed.

Lemma outside_cut b target n t mid steps final rest :
  Cut b target n t mid steps final rest -> ~InText b target ->
  Remaining n t mid steps final rest.
Proof. intros [[_ Here]|Run] Outside; [contradiction|exact Run]. Qed.

Lemma guard_cut b d target bits steps terminal rest mid :
  SplitAtStores b d target bits steps terminal rest mid ->
  Cut b target 24 (storesStart b d target) mid steps terminal rest.
Proof.
  intros [_ [_ [[Short [_ [Inside _]]]|Later]]].
  - left. exact (conj Short Inside).
  - right. exact Later.
Qed.

Definition SplitAtEnter b d target bits steps terminal rest mid u :=
  drive numericExecute enterCount (State d (W (1675062+b)%Z)) bits = Some (u,mid) /\
  drive numericExecute storeCount (storesStart b d target) mid = Some (u,mid) /\
  drive (tailExecute b) storeCount (storesStart b d target) mid = Some (u,mid) /\
  Cut b target enterCount u mid steps terminal rest.

Theorem split_stores b d target bits steps terminal rest mid u Q :
  SplitAtStores b d target bits steps terminal rest mid ->
  Paired b storeCount Q (storesStart b d target) ->
  drive numericExecute storeCount (storesStart b d target) mid = Some (u,mid) ->
  drive (tailExecute b) storeCount (storesStart b d target) mid = Some (u,mid) ->
  pc terminal = target ->
  SplitAtEnter b d target bits steps terminal rest mid u.
Proof.
  intros Previous Path Numeric LocalRun PC.
  unfold SplitAtEnter. rewrite append_setup_count.
  split; [exact (drive_more _ _ _ _ _ _ _ _ _ (proj1 Previous) Numeric)|].
  split; [exact Numeric|]. split; [exact LocalRun|].
  eapply extend_cut; [exact (paired_aligned _ _ _ _ Path)| |exact Numeric|exact PC|].
  - intros p Inside. unfold InText, InStores in *. lia.
  - exact (guard_cut _ _ _ _ _ _ _ _ Previous).
Qed.

(** When a return occurs in the middle of this particular segment,
    it has the very same suffix and the same decoded execution. *)
Theorem short_stores b n Q s k bits t rest :
  Paired b n Q s -> k < n ->
  drive numericExecute k s bits = Some (t,rest) ->
  InStores b (pc t) /\ rest = bits /\
    forall other, drive (tailExecute b) k s other = Some (t,other).
Proof.
  intros Path Short Run.
  destruct (aligned_split _ _ _ _ _ (paired_aligned _ _ _ _ Path) k bits t rest Run)
    as [[_ [At LocalRun]]|(r & u & more & Count & _)].
  - split; [exact At|]. exact (paired_prefix_bits b n Q s Path k bits t rest ltac:(lia) LocalRun).
  - lia.
Qed.
End X64StoreNumericSplit.
