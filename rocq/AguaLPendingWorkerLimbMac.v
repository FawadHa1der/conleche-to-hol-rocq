(** Each multiply-accumulate writes at base + i + j. A successful
    carry store at base + n + j bounds the next column, independently
    of the argument lengths or the outcome of the reservation sum. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat
  ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLBceLoads
  AguaLReadOnlyCalls AguaLRuntimeSequenceControl AguaLArenaSlots
  AguaLArenaPool AguaLArenaPoolAddress AguaLArenaPoolPrefix
  AguaLPendingScratchPool AguaLPendingPoolLoop
  AguaLPendingWorkerLimbFill AguaLPendingWorkerLimbLoop AguaCheckerSourceProgram.
Import ListNotations X64Words X64CompilerBin AguaL AguaLBceLoads
  AguaLReadOnlyCalls AguaLRuntimeSequenceControl AguaLArenaSlots
  AguaLArenaPool AguaLArenaPoolAddress AguaLArenaPoolPrefix
  AguaLPendingScratchPool AguaLPendingPoolLoop AguaLPendingWorkerLimbFill.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingWorkerLimbMac.
Local Notation P := AguaCheckerSourceProgram.
Local Opaque AguaCheckerSourceProgram exec invoke W U add set64 bound.

Definition write r i j value :=
  St64T 0 (Var r) (Binary BAdd (Var (Datatypes.S r)) (Binary BAdd (Var i) (Var j))) value.
Definition Column base r n j s := Pointer base r s /\
  U (poolIndex base) + U (locals s n) + U (locals s j) < 1099511627776.

Lemma store_two base r i j v k s sig t :
  poolTier base = W 1 -> Column base r i j s ->
  step P (exec P k) (write r i j v) s = Ok (sig,t) ->
  sig = Normal /\ PoolPrefixAgree (heap s) (heap t) base /\
  U (poolIndex base) + U (locals s i) + U (locals s j) < capacity (heap s).
Proof.
  intros Hot [[Tier [Index Small]] Fits] Run.
  cbn [write step evalE bind] in Run. rewrite Tier,Index in Run.
  destruct (evalE v s) as [value|err]; cbn [bind] in Run; [|discriminate].
  lazymatch type of Run with context [bound ?a ?xs] =>
    destruct (bound a xs) eqn:Room end; [|discriminate].
  injection Run as Signal Last. subst sig t.
  pose proof (pool_index_bound base) as Pos.
  pose proof (AguaLPendingWorkerLimbFill.plus (locals s i) (locals s j) ltac:(lia)) as Sum.
  assert (Space : U (poolIndex base) + U (add (locals s i) (locals s j)) < 1099511627776)
    by (rewrite Sum;lia).
  destruct (observed (heap s) base (add (locals s i) (locals s j)) value Hot Space Room)
    as [Agree Size]. rewrite Sum in Size.
  split; [reflexivity|]. split; [exact Agree|lia].
Qed.

Definition inner i n a b v tail :=
  cycle i n (Seq a (Seq b (Seq (write 12 i 7 v) tail))).
Definition stable := [13%nat;1%nat;7%nat].
Definition prefix := [13%nat;1%nat;7%nat;6%nat].
Definition Body a b v tail :=
  Seq a (Seq b (Seq (write 12 6 7 v) tail)).
Definition Mac a b v tail :=
  compatible 12 stable (Body a b v tail) = true /\
  compatible 12 prefix (Seq a b) = true /\
  readOnlyCallsb reader (Seq a b) = true /\ readOnlyCallsb reader tail = true.

Lemma move base s t :
  Saved 12 stable s t -> Column base 12 1 7 s -> Column base 12 1 7 t.
Proof.
  intros Frame [Ptr Fits]. split; [exact (pass _ _ _ _ _ Frame (or_introl eq_refl) Ptr)|].
  destruct Frame as [Loc _].
  rewrite (Loc 1%nat (or_intror (or_intror (or_introl eq_refl)))),
    (Loc 7%nat (or_intror (or_intror (or_intror (or_introl eq_refl))))).
  exact Fits.
Qed.

Lemma mac_step base a b v tail k s sig t :
  poolTier base = W 1 -> Mac a b v tail -> Column base 12 1 7 s ->
  U (locals s 6) < U (locals s 1) ->
  step P (exec P k) (Body a b v tail) s = Ok (sig,t) ->
  sig = Normal /\ Column base 12 1 7 t /\ PoolPrefixAgree (heap s) (heap t) base.
Proof.
  intros Hot (Clean & Front & Before & After) Ready Guard Run.
  destruct (loop k 12 stable _ _ _ _ Run Clean (proj1 (proj1 Ready))) as [N Saved].
  split;[exact N|]. split; [exact (move _ _ _ Saved Ready)|].
  unfold Body in Run. rewrite <- runtime_sequence_associate in Run.
  destruct (AguaLPendingWorkerLimbLoop.sequential _ _ _ _ _ _ Run) as (st & u & Prefix & More).
  destruct (loop k 12 prefix _ _ _ _ Prefix Front (proj1 (proj1 Ready))) as [Normal1 Frame].
  destruct (AguaLPendingWorkerLimbLoop.sequential _ _ _ _ _ _ (More Normal1))
    as (out & w & Store & End).
  assert (Cell : Column base 12 6 7 u).
  { split;[exact (pass _ _ _ _ _ Frame (or_introl eq_refl) (proj1 Ready))|].
    destruct Frame as [Loc _]. destruct Ready as [_ Fits].
    rewrite (Loc 6%nat (or_intror (or_intror (or_intror (or_intror (or_introl eq_refl)))))),
      (Loc 7%nat (or_intror (or_intror (or_intror (or_introl eq_refl))))). lia. }
  destruct (store_two base 12 6 7 v k u out w Hot Cell Store) as [Done [Agree _]].
  rewrite (AguaLPendingWorkerLimbLoop.unchanged _ _ _ _ _ After (End Done)).
  rewrite (AguaLPendingWorkerLimbLoop.unchanged _ _ _ _ _ Before Prefix) in Agree. exact Agree.
Qed.

Lemma mac base a b v tail k s sig t :
  poolTier base = W 1 -> Mac a b v tail -> Column base 12 1 7 s ->
  step P (exec P k) (inner 6 1 a b v tail) s = Ok (sig,t) ->
  sig = Normal /\ Column base 12 1 7 t /\ PoolPrefixAgree (heap s) (heap t) base.
Proof.
  intros Hot Form Ready Run. rewrite <- exec_unroll in Run.
  destruct (scan base 6 1 (Body a b v tail) (Column base 12 1 7)
    (fun k s sig t => mac_step base a b v tail k s sig t Hot Form) _ _ _ _ Ready Run)
    as (Done & Last & _ & Agree). exact (conj Done (conj Last Agree)).
Qed.

Definition carry := Seq (write 12 1 7 (Var 8)) (inc 7).
Lemma carry_step base k s sig t :
  poolTier base = W 1 -> Column base 12 1 7 s ->
  step P (exec P k) carry s = Ok (sig,t) ->
  sig = Normal /\ Column base 12 1 7 t /\ PoolPrefixAgree (heap s) (heap t) base.
Proof.
  intros Hot Ready Run.
  destruct (loop k 12 [13%nat;1%nat] carry s sig t Run eq_refl (proj1 (proj1 Ready)))
    as [N Frame].
  pose proof (pass _ _ _ _ _ Frame (or_introl eq_refl) (proj1 Ready)) as Ptr.
  destruct Frame as [Loc _]. pose proof (Loc 1%nat (or_intror (or_intror (or_introl eq_refl)))) as Width.
  destruct (AguaLPendingWorkerLimbLoop.sequential k (write 12 1 7 (Var 8)) (inc 7) s sig t Run)
    as (st & u & Store & Last).
  destruct (store_two base 12 1 7 (Var 8) k s st u Hot Ready Store) as [Done [Agree Size]].
  destruct (loop k 12 [7%nat] _ _ _ _ Store eq_refl (proj1 (proj1 Ready))) as [_ [Keep _]].
  specialize (Last Done). cbn [inc step evalE bind] in Last. injection Last as Signal End.
  subst t. split;[exact N|]. split; [split; [exact Ptr|]|exact Agree].
  rewrite Width. cbn [locals setLoc Nat.eqb].
  rewrite (Keep 7%nat (or_intror (or_introl eq_refl))).
  change (U (poolIndex base) + U (locals s 1) + U (add (locals s 7) (W 1)) < 1099511627776).
  pose proof (pool_index_bound base). pose proof (U_range (locals s 1)).
  destruct Ready as [[_ [_ Small]] _]. change (capacity (heap s) < 1099511627776) in Small.
  rewrite next by lia. lia.
Qed.

Definition outer input a b v tail :=
  Seq (Assign 10 input) (Seq (Assign 8 (Const (W 0))) (Seq (Assign 6 (Const (W 0)))
    (Seq (inner 6 1 a b v tail) carry))).
Local Opaque inner carry.
Lemma column_step base input a b v tail k s sig t :
  poolTier base = W 1 -> Mac a b v tail -> Column base 12 1 7 s ->
  step P (exec P k) (outer input a b v tail) s = Ok (sig,t) ->
  sig = Normal /\ Column base 12 1 7 t /\ PoolPrefixAgree (heap s) (heap t) base.
Proof.
  intros Hot Form Ready Run.
  cbn [outer step evalE bind] in Run.
  destruct (evalE input s) as [value|err]; cbn [step evalE bind] in Run; [|discriminate].
  destruct (bind_ok Run) as [[out u] [Loop Tail]].
  destruct (mac base a b v tail k
    (setLoc (setLoc (setLoc s 10 value) 8 (W 0)) 6 (W 0)) out u Hot Form Ready Loop)
    as [Signal [Live First]]. subst out.
  destruct (carry_step base k u sig t Hot Live Tail) as [Done [Final Last]].
  exact (conj Done (conj Final (pool_prefix_transitive _ _ _ _ First Last))).
Qed.

Theorem columns base input a b v tail k s sig t :
  poolTier base = W 1 -> Mac a b v tail -> Column base 12 1 7 s ->
  step P (exec P k) (cycle 7 3 (outer input a b v tail)) s = Ok (sig,t) ->
  sig = Normal /\ PoolPrefixAgree (heap s) (heap t) base.
Proof.
  intros Hot Form Ready Run. rewrite <- exec_unroll in Run.
  destruct (scan base 7 3 (outer input a b v tail) (Column base 12 1 7)
    (fun k s sig t A _ => column_step base input a b v tail k s sig t Hot Form A)
    _ _ _ _ Ready Run) as (Signal & _ & _ & Agree).
  exact (conj Signal Agree).
Qed.
End AguaLPendingWorkerLimbMac.
