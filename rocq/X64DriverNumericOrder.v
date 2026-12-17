(** Locate the ABI witness relative to the check_a outcome on the
    original numeric run. No freshness or separation of the return
    address is assumed. In particular the return address can occur
    before the end of check_a, even after the first miss. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64ExecutionBound X64NumericExecution
  X64StoreNumericSplit X64MatchedSegment X64MainMoves X64CheckerCallBytes
  X64CheckerDispatch X64DriverCheckAReturn X64DriverCheckAComplete
  X64CheckAComparison X64ReaderNumericTrace X64DriverNumericFirstMiss.
Import X64Words X64 X64ExecutionBound X64NumericExecution X64StoreNumericSplit
  X64MatchedSegment X64MainMoves X64CheckerCallBytes X64CheckerDispatch
  X64DriverCheckAReturn X64DriverCheckAComplete X64CheckAComparison
  X64ReaderNumericTrace X64DriverNumericFirstMiss.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64DriverNumericOrder.

(** A successful drive fixes both its resulting state and its stream.
    Cancellation uses equality of actual stream values, without a
    function extensionality principle. *)
Lemma cancel_drive tick n k :
  forall s bits t tail u last,
  drive tick n s bits = Some (t,tail) ->
  drive tick (n+k) s bits = Some (u,last) ->
  drive tick k t tail = Some (u,last).
Proof.
  induction n as [|n IH]; intros s bits t tail u last First Whole.
  - cbn [drive] in First. injection First as A B. subst t tail. exact Whole.
  - cbn [drive] in First. cbn [Nat.add drive] in Whole.
    destruct (choose (tick s) bits) as [[next more]|]; [|discriminate First].
    exact (IH _ _ _ _ _ _ First Whole).
Qed.

Local Opaque drive numericExecute missCount.

Definition Ordered n s bits m t tail :=
  ((n < m)%nat /\ exists k, m = (n + Datatypes.S k)%nat /\
    drive numericExecute (Datatypes.S k) s bits = Some (t,tail)) \/
  (n = m /\ s = t /\ bits = tail) \/
  ((m < n)%nat /\ exists k, n = (m + Datatypes.S k)%nat /\
    drive numericExecute (Datatypes.S k) t tail = Some (s,bits)).

Lemma order_two d allbits n s bits m t tail :
  drive numericExecute n d allbits = Some (s,bits) ->
  drive numericExecute m d allbits = Some (t,tail) ->
  Ordered n s bits m t tail.
Proof.
  intros A B. destruct (Nat.lt_trichotomy n m) as [Before|[Same|After]].
  - left. split; [exact Before|]. exists (m-n-1)%nat.
    assert (Count : m = (n + Datatypes.S (m-n-1))%nat) by lia.
    split; [exact Count|]. refine (cancel_drive _ n (Datatypes.S (m-n-1)%nat) _ _ _ _ _ _ A _).
    rewrite <- Count. exact B.
  - right. left. subst m. rewrite A in B. injection B as StateEq StreamEq.
    exact (conj eq_refl (conj StateEq StreamEq)).
  - right. right. split; [exact After|]. exists (n-m-1)%nat.
    assert (Count : n = (m + Datatypes.S (n-m-1))%nat) by lia.
    split; [exact Count|]. refine (cancel_drive _ m (Datatypes.S (n-m-1)%nat) _ _ _ _ _ _ B _).
    rewrite <- Count. exact A.
Qed.

Lemma outcome_pc b G input pins u :
  0 <= b -> 2633170 + b < wordModulus ->
  (Stopped b input pins u \/ exists m, Normal b G input pins m u) ->
  InText b (pc u).
Proof.
  intros Low High Cases.
  assert (Inside : forall i, 1500476 <= i < 2633170 -> InText b (W (b+i))).
  { intros i Range. unfold InText. rewrite U_W, Z.mod_small by lia. lia. }
  destruct Cases as [[Fuel|(e & _ & [[Plain _]|[Aborted _]] & _)]|[m Done]].
  - rewrite Fuel. unfold exhaustedPC. apply Inside. lia.
  - rewrite Plain. apply Inside. lia.
  - rewrite Aborted. apply Inside. lia.
  - pose proof (nr_pc _ _ _ _ _ _ Done) as PC.
    pose proof (proj2 (dispatch_addresses b ltac:(unfold DispatchFits; lia))) as Addr.
    unfold InText. rewrite PC, Addr. lia.
Qed.

Definition OrderedComparison b d G target input pins bits steps terminal rest y last :=
  exists k u tail,
    drive numericExecute k y last = Some (u,tail) /\
    drive numericExecute (missCount input pins+k)
      (State d (W (1675062+b))) bits = Some (u,tail) /\
    (Stopped b input pins u \/ exists m, Normal b G input pins m u) /\
    Agreement b input pins u (machine terminal) /\
    InText b (pc u) /\
    Ordered (missCount input pins+k)%nat u tail steps terminal rest /\
    (steps = (missCount input pins+k)%nat ->
       terminal = u /\ rest = tail /\ InText b target) /\
    (target <> pc u -> (steps <= missCount input pins+k)%nat ->
       exists r, (steps + Datatypes.S r = missCount input pins+k)%nat /\
         drive numericExecute (Datatypes.S r) terminal rest = Some (u,tail)).

Lemma order_comparison b d G target input pins bits steps terminal rest y last :
  0 <= b -> 2633170 + b < wordModulus ->
  pc terminal = target ->
  drive numericExecute steps (State d (W (1675062+b))) bits = Some (terminal,rest) ->
  ChosenComparison b d G input pins bits terminal y last ->
  OrderedComparison b d G target input pins bits steps terminal rest y last.
Proof.
  intros Low High PC Whole (k & u & tail & Run & Full & Outcome & Same).
  pose proof (outcome_pc b G input pins u Low High Outcome) as Inside.
  pose proof (order_two _ _ _ _ _ _ _ _ Full Whole) as Order.
  exists k,u,tail. split; [exact Run|]. split; [exact Full|].
  split; [exact Outcome|]. split; [exact Same|]. split; [exact Inside|].
  split; [exact Order|]. split.
  { intro Length. rewrite Length, Full in Whole. injection Whole as StateEq StreamEq.
    split; [symmetry; exact StateEq|]. split; [symmetry; exact StreamEq|].
    rewrite <- PC, <- StateEq. exact Inside. }
  intros Different Short.
  destruct Order as [[Earlier _]|[[_ [Eq _]]|[_ (r & Count & Later)]]].
  - lia.
  - exfalso. apply Different. rewrite <- PC, Eq. reflexivity.
  - exists r. split; [symmetry; exact Count|exact Later].
Qed.
End X64DriverNumericOrder.
