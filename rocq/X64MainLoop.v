(** The literal caller iterates over the 180 word slots.  Prove the
    unsigned ranges and control-flow choices for each number of remaining
    slots. A service request and the next execution from its return PC
    are separate. No claim is made that a foreign service returns. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64CallHoare
  X64SetupStoreBytes X64ExecutionBound X64MainMoves X64OutputSteps
  X64CallerExecution X64PLTExecution X64PrintGuard X64MainAdvise X64MainAdvance
  AguaLGenLea AguaLFrontDecimalLanes.
Import ListNotations X64Words X64 X64Memory X64CallHoare
  X64SetupStoreBytes X64ExecutionBound X64MainMoves X64OutputSteps
  X64CallerExecution X64PLTExecution X64PrintGuard X64MainAdvise X64MainAdvance.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64MainLoop.

Definition regionSize : Z := 6253472382992.
Definition stride : Z := 34359738368.
Definition wordStart : Z := 68719476736.
Definition count : Z := 180.
Definition huge : Z := 2097152.
Definition start base i := base + wordStart + stride * i.
Definition fits base := 0 <= base /\ base + regionSize <= wordModulus.

(** Values of the four live nonvolatile registers at the range test.
    At index count only the counter is used by JE. No memory is read
    at the advanced pointers until the branch has tested it. *)
Definition Cursor base i d :=
  regs d R12 = W stride /\
  regs d RBX = W (start base i + 4194303) /\
  regs d R13 = W (start base i + stride) /\
  regs d RBP = W (count - i).

Definition AlignedSpan base i d :=
  let a := start base i in
  a + huge <= U (lo d) < a + 2*huge /\
  a + stride - 2*huge < U (hi d) <= a + stride - huge /\
  U (lo d) mod huge = 0 /\ U (hi d) mod huge = 0 /\
  U (lo d) < U (hi d) /\
  U (span d) = U (hi d) - U (lo d) /\
  base <= U (lo d) /\ U (hi d) < base + regionSize.

Local Opaque W U add.

(** The 64-bit immediate is a mask of 43 ones above 21 zeros. *)
Lemma page_mask x : 0 <= x < wordModulus ->
  Z.land x (U (W (-2097152))) = 2097152 * (x / 2097152).
Proof.
  intro Range. unfold wordModulus in Range.
  pose proof (Z.div_mod x 2097152 ltac:(lia)) as Split.
  pose proof (Z.mod_pos_bound x 2097152 ltac:(lia)) as Low.
  assert (High : 0 <= x / 2097152 < 2^43).
  { change (0 <= x / 2097152 < 8796093022208). lia. }
  pose proof (AguaLFrontDecimalLanes.land_lane 21 (x mod 2097152) 0
    (x / 2097152) (2^43-1) ltac:(lia) Low ltac:(change (0 <= 0 < 2097152); lia)) as Mask.
  rewrite Z.land_0_r, (AguaLFrontDecimalLanes.land_mask (x / 2097152) 43 ltac:(lia) High) in Mask.
  replace (x mod 2097152 + 2^21 * (x / 2097152)) with x in Mask
    by (change (2^21) with 2097152; lia).
  rewrite U_W. exact Mask.
Qed.

Lemma page_exact x : 0 <= x < wordModulus ->
  page (W x) = W (x - x mod 2097152).
Proof.
  intro Range. unfold page. rewrite (U_W x), Z.mod_small by exact Range.
  rewrite (page_mask x Range). apply (f_equal W).
  pose proof (Z.div_mod x 2097152 ltac:(lia)). lia.
Qed.

Lemma aligned_multiple x : (x - x mod 2097152) mod 2097152 = 0.
Proof.
  replace (x - x mod 2097152) with (x / 2097152 * 2097152)
    by (pose proof (Z.div_mod x 2097152 ltac:(lia)); lia).
  apply Z.mod_mul. lia.
Qed.

Theorem ranges base i d :
  fits base -> 0 <= i < count -> Cursor base i d -> AlignedSpan base i d.
Proof.
  intros Fit Index (_ & Low & High & _).
  set (a := start base i).
  assert (Room : base <= a /\ 0 <= a /\ a + stride < base + regionSize /\
    a + stride < wordModulus).
  { unfold a, start, wordStart, stride, regionSize. unfold count in Index. unfold fits, regionSize in Fit. lia. }
  set (l := a + 4194303).
  set (h := a + stride).
  pose proof (Z.mod_pos_bound l 2097152 ltac:(lia)) as L.
  pose proof (Z.mod_pos_bound h 2097152 ltac:(lia)) as H.
  assert (Left : U (lo d) = l - l mod 2097152).
  { unfold lo. rewrite Low. fold a. fold l. rewrite page_exact, U_W, Z.mod_small;
      unfold l, stride in *; lia. }
  assert (Right : U (hi d) = -2097152 + (h - h mod 2097152)).
  { unfold hi. rewrite High. fold a. fold h.
    rewrite page_exact, AguaLGenLea.W_add_W, U_W, Z.mod_small; unfold h, stride in *; lia. }
  assert (Positive : U (lo d) < U (hi d)) by (unfold l, h, stride in *; lia).
  assert (Len : U (span d) = U (hi d) - U (lo d)).
  { unfold span. rewrite sub_unsigned. apply Z.mod_small.
    pose proof (U_range (hi d)). pose proof (U_range (lo d)). lia. }
  unfold AlignedSpan. cbn zeta. fold a.
  split; [unfold huge, l in *; lia|].
  split; [unfold huge, h in *; lia|].
  split; [rewrite Left; apply aligned_multiple|]. split.
  - rewrite Right. unfold huge. replace (-2097152 + (h - h mod 2097152))
      with ((h / 2097152 - 1) * 2097152)
      by (pose proof (Z.div_mod h 2097152 ltac:(lia)); lia).
    apply Z.mod_mul. lia.
  - split; [exact Positive|]. split; [exact Len|]. unfold l, h in *. lia.
Qed.

Lemma counter base i d :
  0 <= i < count -> Cursor base i d -> U (regs d RBP) = count-i.
Proof.
  intros Index (_ & _ & _ & C). rewrite C, U_W.
  apply Z.mod_small. unfold count, wordModulus in *. lia.
Qed.

Lemma advance_cursor base i d :
  0 <= i < count -> Cursor base i d -> Cursor base (i+1) (advanced d).
Proof.
  intros Index State.
  pose proof (counter _ _ _ Index State) as Count.
  destruct State as (Slot & Low & High & C).
  split; [exact Slot|]. split.
  - change (add (regs d R12) (regs d RBX) = W (start base (i+1) + 4194303)).
    rewrite Slot, Low, AguaLGenLea.W_add_W. apply (f_equal W). unfold start. ring.
  - split.
    + change (add (regs d R12) (regs d R13) = W (start base (i+1) + stride)).
      rewrite Slot, High, AguaLGenLea.W_add_W. apply (f_equal W). unfold start. ring.
    + change (sub (regs d RBP) (W 1) = W (count-(i+1))).
      unfold sub. rewrite Count, U_W. change (W (count-i-1) = W (count-(i+1))).
      apply (f_equal W). ring.
Qed.

Definition nextPC i : Z := if i+1 =? count then 1498871 else 1498827.

Theorem step_counter b base i d bits :
  0 <= i < count -> Cursor base i d -> AdvanceAt (dmem d) b ->
  drive loopExecute 4 (State d (site b 1498816)) bits =
    Some (State (advanced d) (site b (nextPC i)),bits) /\
  Cursor base (i+1) (advanced d).
Proof.
  intros Index State Code. split; [|exact (advance_cursor _ _ _ Index State)].
  pose proof (X64MainAdvance.update b d bits Code) as Step.
  rewrite (counter _ _ _ Index State) in Step.
  assert (Same : (count-i =? 1) = (i+1 =? count)).
  { apply Bool.eq_true_iff_eq. rewrite !Z.eqb_eq. lia. }
  rewrite Same in Step. exact Step.
Qed.

(** Each of the 180 active indices leads to an advice request. The
    unsigned JBE path is impossible even at an unaligned mapping. *)
Theorem request b base i d bits :
  fits base -> 0 <= i < count -> Cursor base i d ->
  HintAt (dmem d) b -> (exists v, load 8 (dmem d) (callSP d) = Some v) ->
  let out := callState (hintArgs d bits) (site b 1498869) in
  AlignedSpan base i d /\
  drive loopExecute 9 (State d (site b 1498827)) bits =
    Some (State out (site b 2633440),skip (skip bits)) /\
  regs out RDI = lo d /\ regs out RSI = span d /\ regs out RDX = W 14 /\
  regs out RSP = callSP d /\
  load 8 (dmem out) (regs out RSP) = Some (U (site b 1498869)) /\
  Cursor base i out.
Proof.
  intros Fit Index State Code Slot out.
  pose proof (ranges _ _ _ Fit Index State) as Range.
  split; [exact Range|].
  destruct Range as (_ & _ & _ & _ & Positive & _).
  destruct (positive_request b d bits Code Positive Slot)
    as (Run & Arg & Len & Flag & SP & Ret).
  split; [exact (lift_plt _ _ _ _ (lift_caller _ _ _ _ Run))|].
  split; [exact Arg|]. split; [exact Len|]. split; [exact Flag|].
  split; [exact SP|]. split; [exact Ret|]. exact State.
Qed.

(** The actual return PC, the jump to the loop increment, the four
    advance instructions, and the indexed next PC. Only the live
    register facts need survive an intervening call for this rule. *)
Theorem resume_counter b base i d bits :
  0 <= i < count -> Cursor base i d ->
  HintAt (dmem d) b -> AdvanceAt (dmem d) b ->
  drive loopExecute 5 (State d (site b 1498869)) bits =
    Some (State (advanced d) (site b (nextPC i)),bits) /\
  Cursor base (i+1) (advanced d) /\
  (i < 179 -> nextPC i = 1498827) /\
  (i = 179 -> nextPC i = 1498871).
Proof.
  intros Index State Hint Code.
  destruct (step_counter b base i d bits Index State Code) as [Steps Next].
  split.
  - exact (X64MainMoves.drive_more loopExecute 1 4 _ _ _ _ _ _
      (lift_plt _ _ _ _ (lift_caller _ _ _ _ (resume_step b d bits Hint))) Steps).
  - split; [exact Next|]. unfold nextPC, count. split.
    + intro Less. rewrite (proj2 (Z.eqb_neq (i+1) 180) ltac:(lia)). reflexivity.
    + intro Last. subst i. reflexivity.
Qed.

End X64MainLoop.
Print Assumptions X64MainLoop.ranges X64MainLoop.request X64MainLoop.resume_counter.
