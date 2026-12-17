(** Continue the numeric ABI drive with one of the local decoders.
    Equal complete effects give equal dynamic accesses. The extra Fixed
    check is used solely on segments without undefined flag choices. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64SetupStoreBytes
  X64DecodeChecker X64SizedImage X64ExecutionBound X64NumericExecution
  X64MainMoves X64AlignedPrefix X64GuardNumericBytes X64StoreNumericBytes
  X64StoreNumericSplit.
Import X64Words X64 X64Memory X64SetupStoreBytes
  X64DecodeChecker X64SizedImage X64ExecutionBound X64NumericExecution
  X64MainMoves X64AlignedPrefix X64GuardNumericBytes X64StoreNumericBytes
  X64StoreNumericSplit.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64MatchedSegment.
Local Opaque numericExecute.

Fixpoint Lockstep (tick:state -> effect state) b (n:nat) (Q:state -> Prop) (s:state) : Prop :=
  match n with
  | O => Q s
  | Datatypes.S k =>
      InText b (pc s) /\ numericExecute s = tick s /\
      Fixed (tick s) /\ All (Lockstep tick b k Q) (tick s)
  end.

Lemma lockstep_aligned tick b n Q s :
  Lockstep tick b n Q s -> Aligned tick (InText b) n Q s.
Proof.
  revert s. induction n as [|n IH]; intros s Path.
  - exact Path.
  - destruct Path as [Here [Same [_ Tail]]].
    split; [exact Here|]. split; [exact Same|]. eapply All_mono; [exact IH|exact Tail].
Qed.

Theorem lockstep_drive tick b n Q s :
  Lockstep tick b n Q s -> forall bits, exists t,
    drive numericExecute n s bits = Some (t,bits) /\
    drive tick n s bits = Some (t,bits) /\ Q t.
Proof.
  revert s. induction n as [|n IH]; intros s Path bits.
  - exists s. exact (conj eq_refl (conj eq_refl Path)).
  - destruct Path as [_ [Same [Stable Tail]]].
    destruct (proj1 (choose_spec _ _) Tail bits) as (u & mid & Step & Later).
    destruct (fixed_step _ Stable bits u mid Step) as [Unchanged _]. subst mid.
    destruct (IH u Later bits) as (t & Numeric & LocalRun & Post).
    exists t. cbn [drive]. rewrite Same, Step. exact (conj Numeric (conj LocalRun Post)).
Qed.

Definition Point b target initial bits steps terminal rest n s mid :=
  drive numericExecute n initial bits = Some (s,mid) /\
  Cut b target n s mid steps terminal rest.

Theorem advance_point tick b target initial bits steps terminal rest n s mid m Q :
  pc terminal = target -> Point b target initial bits steps terminal rest n s mid ->
  Lockstep tick b m Q s ->
  exists t, Point b target initial bits steps terminal rest (n+m)%nat t mid /\
    drive numericExecute m s mid = Some (t,mid) /\
    drive tick m s mid = Some (t,mid) /\ Q t.
Proof.
  intros PC [Previous Remaining] Path.
  destruct (lockstep_drive tick b m Q s Path mid) as (t & Numeric & LocalRun & Post).
  exists t. split; [|exact (conj Numeric (conj LocalRun Post))].
  split; [exact (drive_more _ _ _ _ _ _ _ _ _ Previous Numeric)|].
  exact (extend_cut tick (InText b) n m Q s mid t mid b target steps terminal rest
    (lockstep_aligned tick b m Q s Path) (fun _ H => H) Numeric PC Remaining).
Qed.

(** This eliminator uses only the two defining equations of a local
    n-step predicate. Its trace must start from precisely the same state. *)
Lemma drive_post (tick:state -> effect state)
    (run:nat -> (state -> Prop) -> state -> Prop) :
  (forall Q s, run O Q s -> Q s) ->
  (forall n Q s, run (Datatypes.S n) Q s -> All (run n Q) (tick s)) ->
  forall n Q s, run n Q s -> forall bits t rest,
    drive tick n s bits = Some (t,rest) -> Q t.
Proof.
  intros Done Step n Q. induction n as [|n IH]; intros s Path bits t rest Trace.
  - cbn [drive] in Trace. injection Trace as A B. subst t. exact (Done Q s Path).
  - destruct (proj1 (choose_spec _ _) (Step n Q s Path) bits)
      as (u & mid & Choice & Later).
    cbn [drive] in Trace. rewrite Choice in Trace. exact (IH u Later mid t rest Trace).
Qed.

Lemma locked_step tick b n Q d p next symbols op xs width :
  InText b p -> BytesAt (dmem d) p xs -> List.length xs = width ->
  (width <= 15)%nat -> offset p width = next ->
  decodeAt symbols (targetName op) p xs = Some (op,width) ->
  tick (State d p) = EffectAt symbols p next op d ->
  Fixed (EffectAt symbols p next op d) ->
  All (Lockstep tick b n Q)
    (interp symbols next op d (fun t => Done (State t next)) (fun a t => Done (State t a))) ->
  Lockstep tick b (Datatypes.S n) Q (State d p).
Proof.
  intros Inside Loaded Size Width Link Decode Small Stable Tail.
  subst width. split; [exact Inside|]. rewrite Small. split; [|exact (conj Stable Tail)].
  rewrite <- Link. exact (numeric_single symbols p xs op d Loaded Width Decode).
Qed.

Lemma stable_read p next d a (k:word -> data -> effect state) :
  (forall v, Fixed (k v d)) -> Fixed (ExecAccess p next (readMem 8 d a k)).
Proof. intro Step. unfold readMem. destruct (load 8 (dmem d) a) as [v|]; [exact (Step (W v))|exact I]. Qed.

Lemma stable_write p next d a v dest :
  Fixed (ExecAccess p next (writeMem 8 d a v (fun t => Done (State t dest)))).
Proof. unfold writeMem. destruct (load 8 (dmem d) a); exact I. Qed.

Lemma stable_branch labels p next cc name d :
  Fixed (EffectAt labels p next (JumpIf cc name) d).
Proof. unfold EffectAt. cbn [interp]. destruct (test cc (status d)); exact I. Qed.

Lemma relative_address p n delta :
  add (offset p n) (W delta) = W (U p + Z.of_nat n + delta).
Proof.
  unfold add, offset. rewrite !U_W, W_add_mod.
  now rewrite (Z.add_comm _ (delta mod wordModulus)), W_add_mod, (Z.add_comm delta).
Qed.
End X64MatchedSegment.
