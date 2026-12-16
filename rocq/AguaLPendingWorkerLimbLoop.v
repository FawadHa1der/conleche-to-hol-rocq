(** A successful guarded limb iteration writes at (saved index + i).
    The bound is checked against the *current* width on each iteration.
    Neither the arithmetic arguments nor the loop counter need an
    external size assumption. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat
  ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLBceLoads
  AguaLReadOnlyCalls AguaLRuntimeSequenceControl AguaLArenaPool AguaLArenaPoolAddress
  AguaLArenaPoolPrefix AguaLPendingPoolLoop AguaLPendingWorkerPoolPrefix
  AguaCheckerSourceProgram.
Import ListNotations X64Words X64CompilerBin AguaL AguaLBceLoads
  AguaLReadOnlyCalls AguaLRuntimeSequenceControl AguaLArenaPool AguaLArenaPoolAddress
  AguaLArenaPoolPrefix AguaLPendingPoolLoop.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingWorkerLimbLoop.
Local Notation P := AguaCheckerSourceProgram.
Local Opaque AguaCheckerSourceProgram exec invoke W U add set64 bound.

Definition place r i value :=
  St64T 0 (Var r) (Binary BAdd (Var (Datatypes.S r)) (Var i)) value.
Definition iter c := While (Compare Ult (Var 6) (Var 5)) c.
Definition regs r := [4%nat;5%nat;Datatypes.S r].
Definition Round r c :=
  compatible r (regs r) c = true /\
  exists first second v tail,
    c = Seq first (Seq second (Seq (place r 6 v) tail)) /\
    compatible r [6%nat;Datatypes.S r] (Seq first second) = true /\
    readOnlyCallsb reader (Seq first second) = true /\
    readOnlyCallsb reader tail = true.

Lemma sequential k a b s sig t :
  step P (exec P k) (Seq a b) s = Ok (sig,t) ->
  exists st u, step P (exec P k) a s = Ok (st,u) /\
    (st = Normal -> step P (exec P k) b u = Ok (sig,t)).
Proof.
  cbn [step]. intro Run. destruct (bind_ok Run) as [[st u] [First Rest]].
  exists st,u. split; [exact First|]. intro Eq. subst st. exact Rest.
Qed.

Lemma unchanged k c s sig t : readOnlyCallsb reader c = true ->
  step P (exec P k) c s = Ok (sig,t) -> heap t = heap s.
Proof.
  intros Safe Run. rewrite <- exec_unroll in Run.
  exact (read_only_exec reader P (read_only_program_closed _ _ closed) _ _ _ _ _ Safe Run).
Qed.

Lemma write k r i value s sig t base :
  poolTier base = W 1 ->
  locals s r = W 1 -> locals s (Datatypes.S r) = poolIndex base ->
  U (poolIndex base) + U (locals s i) < 1099511627776 ->
  step P (exec P k) (place r i value) s = Ok (sig,t) ->
  sig = Normal /\ PoolPrefixAgree (heap s) (heap t) base.
Proof.
  intros Hot Tier Index Room Run. cbn [place step evalE bind] in Run.
  rewrite Tier,Index in Run.
  destruct (evalE value s) as [v|err]; cbn [bind] in Run; [|discriminate].
  lazymatch type of Run with context [bound ?a ?xs] => destruct (bound a xs) end;
    [|discriminate].
  injection Run as Signal Last. subst sig t. split; [reflexivity|]. cbn [heap setHeap].
  pose proof (AguaLPendingWorkerPoolPrefix.store (heap s) (add base (locals s i)) v
    (eq_trans (pool_slice_tier _ _ Room) Hot)) as Store.
  unfold poolStore in Store.
  rewrite (pool_slice_tier _ _ Room),(pool_slice_index _ _ Room),Hot in Store.
  intros a Earlier. apply Store. rewrite (pool_slice_add_unsigned _ _ Room).
  pose proof (U_range (locals s i)). lia.
Qed.

Lemma one k r c s sig t base :
  Round r c -> poolTier base = W 1 ->
  locals s r = W 1 -> locals s (Datatypes.S r) = poolIndex base ->
  U (poolIndex base) + U (locals s 6) < 1099511627776 ->
  step P (exec P k) c s = Ok (sig,t) -> PoolPrefixAgree (heap s) (heap t) base.
Proof.
  intros [_ (a & b & v & tail & Shape & Clean & Reads & End)] Hot Tier Index Room Run.
  subst c. rewrite <- runtime_sequence_associate in Run.
  destruct (sequential _ _ _ _ _ _ Run) as (st & u & Before & After).
  destruct (loop _ _ _ _ _ _ _ Before Clean Tier) as [Signal [Loc _]].
  destruct (sequential _ _ _ _ _ _ (After Signal)) as (out & w & Store & Rest).
  assert (I : locals u (Datatypes.S r) = poolIndex base).
  { rewrite (Loc (Datatypes.S r) (or_intror (or_intror (or_introl eq_refl)))). exact Index. }
  assert (Space : U (poolIndex base) + U (locals u 6) < 1099511627776).
  { rewrite (Loc 6%nat (or_intror (or_introl eq_refl))). exact Room. }
  destruct (write _ _ _ _ _ _ _ _ Hot (eq_trans (Loc r (or_introl eq_refl)) Tier)
    I Space Store) as [Done Agree].
  rewrite (unchanged _ _ _ _ _ End (Rest Done)).
  rewrite (unchanged _ _ _ _ _ Reads Before) in Agree. exact Agree.
Qed.

Lemma iterations fuel r c s sig t base :
  Round r c -> poolTier base = W 1 ->
  locals s r = W 1 -> locals s (Datatypes.S r) = poolIndex base ->
  U (poolIndex base) + U (locals s 5) < 1099511627776 ->
  exec P fuel (iter c) s = Ok (sig,t) -> PoolPrefixAgree (heap s) (heap t) base.
Proof.
  intros Form Hot. revert s sig t. induction fuel as [|k IH];
    intros s sig t Tier Index Room Run; [rewrite exec_zero in Run;discriminate|].
  rewrite exec_unroll in Run. cbn [iter step evalC evalCmp evalE bind] in Run.
  destruct (U (locals s 6) <? U (locals s 5)) eqn:Guard; cbn [bind] in Run.
  - apply Z.ltb_lt in Guard.
    destruct (bind_ok Run) as [[out u] [Body More]].
    destruct (loop _ _ _ _ _ _ _ Body (proj1 Form) Tier) as [N [Loc _]]. subst out.
    assert (Cell : U (poolIndex base) + U (locals s 6) < 1099511627776) by lia.
    apply (pool_prefix_transitive _ (heap u) _ _ (one _ _ _ _ _ _ _ Form Hot Tier Index Cell Body)).
    apply (IH u sig t); [| | |exact More].
    + rewrite (Loc r (or_introl eq_refl)). exact Tier.
    + rewrite (Loc (Datatypes.S r) (or_intror (or_intror (or_intror (or_introl eq_refl))))). exact Index.
    + rewrite (Loc 5%nat (or_intror (or_intror (or_introl eq_refl)))). exact Room.
  - injection Run as Signal Last. subst t. apply pool_prefix_reflexive.
Qed.
End AguaLPendingWorkerLimbLoop.
