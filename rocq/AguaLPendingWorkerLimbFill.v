(** A failed store cannot belong to a successful loop. Use each actual
    store's physical bound to bound the next counter. In particular,
    the multiplication guard alone would bound only a wrapped sum. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat
  ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLBceLoads
  AguaLArenaSlots AguaLArenaPool AguaLArenaPoolAddress AguaLArenaPoolPrefix
  AguaLPendingScratchPool AguaLPendingPoolLoop AguaLPendingWorkerPoolPrefix
  AguaCheckerSourceProgram.
Import ListNotations X64Words X64CompilerBin AguaL AguaLBceLoads AguaLArenaSlots
  AguaLArenaPool AguaLArenaPoolAddress AguaLArenaPoolPrefix AguaLPendingScratchPool.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingWorkerLimbFill.
Local Notation P := AguaCheckerSourceProgram.

Definition Pointer base r s :=
  locals s r = W 1 /\ locals s (Datatypes.S r) = poolIndex base /\ Upper (heap s).
Definition cycle i n body := While (Compare Ult (Var i) (Var n)) body.
Definition inc i := Assign i (Binary BAdd (Var i) (Const (W 1))).
Definition clearCell r i :=
  Seq (St64T 0 (Var r) (Binary BAdd (Var (Datatypes.S r)) (Var i)) (Const (W 0))) (inc i).

Lemma tier : tierA 0 (W 1) = Tiered 0 true.
Proof. reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram exec invoke set64 W U add.

Lemma pass r base xs s t :
  AguaLPendingPoolLoop.Saved r xs s t -> In (Datatypes.S r) xs ->
  Pointer base r s -> Pointer base r t.
Proof.
  intros (Loc & _ & Cap & _) InX [Hi [Index Small]].
  unfold Pointer. rewrite (Loc r (or_introl eq_refl)),(Loc (Datatypes.S r) (or_intror InX)).
  split;[exact Hi|]. split;[exact Index|].
  change (capacity (heap t) < 1099511627776). rewrite Cap. exact Small.
Qed.

Lemma observed m base i v :
  poolTier base = W 1 ->
  U (poolIndex base) + U i < 1099511627776 ->
  bound (add (poolIndex base) i) (words m (tierA 0 (W 1))) = true ->
  PoolPrefixAgree m (set64 m (tierA 0 (W 1)) (add (poolIndex base) i) v) base /\
  U (poolIndex base) + U i < capacity m.
Proof.
  intros Hot Fits Room. split.
  - pose proof (AguaLPendingWorkerPoolPrefix.store m (add base i) v
      (eq_trans (pool_slice_tier _ _ Fits) Hot)) as Agree.
    unfold poolStore in Agree.
    rewrite (pool_slice_tier _ _ Fits),(pool_slice_index _ _ Fits),Hot in Agree.
    intros a Before. apply Agree. rewrite (pool_slice_add_unsigned _ _ Fits).
    pose proof (U_range i). lia.
  - rewrite tier in Room. unfold bound in Room. apply Z.ltb_lt in Room.
    rewrite add_unsigned,Z.mod_small in Room; [exact Room|].
    pose proof (pool_index_bound base). pose proof (U_range i). unfold wordModulus;lia.
Qed.

Lemma plus a b :
  U a + U b < 1099511627776 -> U (add a b) = U a + U b.
Proof.
  intros Fits. rewrite add_unsigned. apply Z.mod_small.
  pose proof (U_range a). pose proof (U_range b). unfold wordModulus;lia.
Qed.

Lemma next a : U a < 1099511627776 -> U (add a (W 1)) = U a + 1.
Proof.
  intros Fits. rewrite add_unsigned,one_unsigned. apply Z.mod_small.
  pose proof (U_range a). unfold wordModulus;lia.
Qed.

Local Opaque bound.
Lemma scan base i n body (I : state -> Prop) :
  (forall k s sig t, I s -> U (locals s i) < U (locals s n) ->
    step P (exec P k) body s = Ok (sig,t) ->
    sig = Normal /\ I t /\ PoolPrefixAgree (heap s) (heap t) base) ->
  forall fuel s sig t, I s ->
    exec P fuel (cycle i n body) s = Ok (sig,t) ->
    sig = Normal /\ I t /\ U (locals t n) <= U (locals t i) /\
    PoolPrefixAgree (heap s) (heap t) base.
Proof.
  intros Each fuel. induction fuel as [|k IH]; intros s sig t Start Run;
    [rewrite exec_zero in Run;discriminate|].
  rewrite exec_unroll in Run. cbn [cycle step evalC evalCmp evalE bind] in Run.
  destruct (U (locals s i) <? U (locals s n)) eqn:Guard; cbn [bind] in Run.
  - apply Z.ltb_lt in Guard. destruct (bind_ok Run) as [[out u] [Body More]].
    destruct (Each k _ _ _ Start Guard Body) as [N [Ready First]]. subst out.
    destruct (IH _ _ _ Ready More) as (Done & Final & Test & Last).
    exact (conj Done (conj Final (conj Test (pool_prefix_transitive _ _ _ _ First Last)))).
  - apply Z.ltb_ge in Guard. injection Run as N End. subst sig t.
    exact (conj eq_refl (conj Start (conj Guard (pool_prefix_reflexive _ _)))).
Qed.

Definition Fill base r i s := Pointer base r s /\
  U (poolIndex base) + U (locals s i) < 1099511627776.
Lemma clear_step base r i k s sig t :
  poolTier base = W 1 ->
  AguaLPendingPoolLoop.compatible r [Datatypes.S r] (clearCell r i) = true ->
  Fill base r i s -> step P (exec P k) (clearCell r i) s = Ok (sig,t) ->
  sig = Normal /\ Fill base r i t /\ PoolPrefixAgree (heap s) (heap t) base.
Proof.
  intros Hot Clean [Ptr Fits] Run.
  destruct (AguaLPendingPoolLoop.loop k r [Datatypes.S r] _ _ _ _ Run Clean (proj1 Ptr))
    as [Signal Saved].
  pose proof (pass r base _ _ _ Saved (or_introl eq_refl) Ptr) as After.
  destruct Ptr as [Tier [Index Small]].
  cbn [clearCell inc step evalE bind] in Run. rewrite Tier,Index in Run.
  change (evalBin BAdd (poolIndex base) (locals s i)) with (add (poolIndex base) (locals s i)) in Run.
  destruct (bound (add (poolIndex base) (locals s i)) (words (heap s) (tierA 0 (W 1))))
    eqn:Room; cbn [step evalE bind] in Run; [|discriminate].
  injection Run as N End. subst t.
  destruct (observed _ _ _ (W 0) Hot Fits Room) as [Agree Size].
  split;[exact Signal|]. split; [split;[exact After|]|exact Agree].
  cbn [locals setLoc setHeap]. rewrite Nat.eqb_refl.
  change (U (poolIndex base) + U (add (locals s i) (W 1)) < 1099511627776).
  pose proof (pool_index_bound base). change (capacity (heap s) < 1099511627776) in Small.
  rewrite next by lia. lia.
Qed.

Theorem fill base r i n k s sig t :
  poolTier base = W 1 ->
  AguaLPendingPoolLoop.compatible r [Datatypes.S r] (clearCell r i) = true ->
  Pointer base r s -> locals s i = W 0 ->
  step P (exec P k) (cycle i n (clearCell r i)) s = Ok (sig,t) ->
  sig = Normal /\ Pointer base r t /\
  U (poolIndex base) + U (locals t n) < 1099511627776 /\
  PoolPrefixAgree (heap s) (heap t) base.
Proof.
  intros Hot Clean Ptr Zero Run. rewrite <- exec_unroll in Run.
  assert (Start : Fill base r i s).
  { split; [exact Ptr|]. rewrite Zero,zero_unsigned,Z.add_0_r. exact (proj2 (pool_index_bound _)). }
  destruct (scan base i n (clearCell r i) (Fill base r i)
    (fun k s sig t A _ => clear_step base r i k s sig t Hot Clean A) _ _ _ _ Start Run)
    as (Signal & [After Size] & Test & Agree).
  split; [exact Signal|]. split; [exact After|]. split; [lia|exact Agree].
Qed.
End AguaLPendingWorkerLimbFill.
