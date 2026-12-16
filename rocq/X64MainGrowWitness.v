(** One concrete service model, separate from the generic trace proof.
    The reader can always deliver a single byte when nonempty. The
    allocator rehomes the prefix immediately above the image. A single
    range bound suffices for all doublings including a final exact fill.
    These model events do not implement libc or the Linux kernel. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64MemoryFrames X64SetupStoreBytes
  X64ExecutionBound X64MainReadNop X64ELFMapping X64OutputSteps X64OutputFrame X64OutputBytes X64MainArgvReturn
  X64MainClose X64MainReadRequest X64MainReadEOF X64MainReadBytes X64MainReadStep
  X64MainReadEntry X64MainReadLoop X64MainReadWitness X64MainGrowCode X64MainGrowCall
  X64MainGrowReturn X64MainGrowNext X64MainGrowLoop AguaLPhysicalLayout AguaLPhysicalMemory.
Import ListNotations X64Words X64 X64Memory X64MemoryFrames X64SetupStoreBytes
  X64ExecutionBound X64MainReadNop X64ELFMapping X64OutputSteps X64OutputFrame X64OutputBytes X64MainArgvReturn
  X64MainClose X64MainReadRequest X64MainReadEOF X64MainReadBytes X64MainReadStep
  X64MainReadEntry X64MainReadLoop X64MainReadWitness X64MainGrowCode X64MainGrowCall
  X64MainGrowReturn X64MainGrowNext X64MainGrowLoop AguaLPhysicalLayout AguaLPhysicalMemory.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module X64MainGrowWitness.

Definition arena b := W (2642696+b).
Definition rehome b req xs :=
  setReg (setMem req (inject (dmem req) (arena b) xs)) RAX (arena b).

Definition resizeSample b : Allocator := fun src tgt =>
  let req := machine src in
  pc src = site b 2633424 /\
  exists xs, amount xs = U (regs req R14) /\
    U (regs req RSI) = 2 * amount xs /\
    BytesAt (dmem req) (regs req RDI) xs /\
    tgt = State (rehome b req xs) (site b 1499878).

Local Opaque W U load store.

Lemma resize_model f b sp jobs desc input :
  0 <= b -> Z.of_nat (sp+48) < wordModulus -> FileAt f 1495782 returnAccept ->
  2642696+b + 2 * amount input <= Z.of_nat sp ->
  Grows (resizeSample b) f b sp jobs desc input.
Proof.
  intros Low Top File Room xs suffix cap ptr req Whole Base Space Args Safe.
  destruct Args as (Old & _ & Double & Len & _ & _ & SP & _ & _ & Image & Size & Before).
  pose proof (amount_nonneg suffix). pose proof (amount_nonneg input).
  assert (BaseValue : U (arena b) = 2642696+b).
  { unfold arena. rewrite U_W. apply Z.mod_small. lia. }
  assert (Fit : U (arena b) + (U cap + U cap) <= Z.of_nat sp).
  { rewrite Whole, amount_app in Room. lia. }
  set (m := inject (dmem req) (arena b) xs).
  assert (Text : forall a pos, Offsets a pos -> m (site b a) = dmem req (site b a)).
  { intros a pos Range. apply outside. left. unfold Offsets in Range.
    rewrite site_value by lia. lia. }
  assert (Stack : forall i, (i < 48)%nat ->
      m (offset (address sp) i) = dmem req (offset (address sp) i)).
  { intros i Bound. apply outside. right. rewrite address_offset, address_value by lia. lia. }
  assert (After : ImageAt f b m).
  { intros a pos Range. rewrite (Text a pos Range). exact (Image a pos Range). }
  exists (rehome b req xs),(site b 1499878). split.
  - split; [reflexivity|]. exists xs. cbn [machine]. rewrite Len, Old.
    split; [exact Size|]. split; [lia|]. split; [exact Before|reflexivity].
  - split.
    + split.
      * split; [exact (fresh_ret _ _ _ File After)|]. split; [reflexivity|]. split.
        -- intros i I. rewrite SP. apply Stack. lia.
        -- exact Text.
      * split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
        apply load_ext. intros j J. rewrite <- (address_offset sp 40), offset_add. apply Stack. lia.
    + split; [|change (2642696+b <= U (arena b)); lia].
      split.
      * change (arena b <> W 0). intro Bad. apply (f_equal U) in Bad.
        rewrite BaseValue, U_W in Bad. change (2642696+b = 0) in Bad. lia.
      * split.
        -- change (U (arena b) + U (add cap cap) <= Z.of_nat sp).
           rewrite (doubled_exact cap (proj2 Safe)). exact Fit.
        -- intros i I. change (m (offset (arena b) i) = dmem req (offset (regs req RDI) i)).
           rewrite Old. assert (New : BytesAt m (arena b) xs) by (apply injected; lia).
           destruct (nth_error xs i) as [x|] eqn:At.
           ++ rewrite (New _ _ At), (Before _ _ At). reflexivity.
           ++ apply nth_error_None in At. unfold amount in Size. lia.
Qed.

Lemma read_model f b sp jobs desc input :
  0 <= b -> Z.of_nat (sp+48) < wordModulus -> FileAt f 1495782 returnAccept ->
  Feeds (sample b input) f b sp jobs desc input /\
  Eof (sample b input) f b sp jobs desc input.
Proof.
  intros Low Top File. split.
  - intros cap ptr xs pending sent Whole Nonzero (Req & Base & Space & Fit) Dest Count.
    destruct pending as [|x tail]; [contradiction|].
    assert (Room : amount [x] <= U (regs sent RDX)) by (change (1 <= U (regs sent RDX)); lia).
    exists [x],tail,(filled sent [x]),(site b 1499878).
    split; [reflexivity|]. split; [unfold Nonempty; cbn; lia|]. split; [exact Room|]. split.
    + split; [reflexivity|]. split.
      * right. split; [unfold Nonempty; cbn; lia|]. exists tail.
        rewrite Whole, skipn_app, skipn_all, Nat.sub_diag. reflexivity.
      * split; [exact Room|reflexivity].
    + exact (sample_copy f b sp jobs desc cap ptr xs [x] sent
        Low Base Space Top File Req Dest Count Room).
  - intros cap ptr sent (Req & Base & Space & Fit) Dest Count.
    assert (Room : amount [] < U (regs sent RDX)) by (change (0 < U (regs sent RDX)); lia).
    exists (filled sent []),(site b 1499878). split.
    + split; [reflexivity|]. split.
      * left. split; [reflexivity|]. apply skipn_all.
      * split; [exact (Z.lt_le_incl _ _ Room)|reflexivity].
    + exact (sample_copy f b sp jobs desc cap ptr input [] sent
        Low Base Space Top File Req Dest Count (Z.lt_le_incl _ _ Room)).
Qed.

Theorem sample_input f b sp jobs path desc cap ptr input sent bits :
  0 <= b -> 2642696+b <= U ptr -> Z.of_nat (sp+48) < wordModulus ->
  GrowFile f -> Below sp ptr cap -> FileAt f 1495782 returnAccept ->
  2642696+b + 2 * amount input <= Z.of_nat sp ->
  FirstRead f b sp jobs path desc cap ptr sent ->
  exists result out rest d,
    Stream (sample b input) (resizeSample b) f b sp jobs desc
      cap ptr [] sent bits input result out rest /\
    CloseAtCall false f b sp jobs desc (used input) result out /\
    drive readExecute 1 (State out (site b 1499878)) rest =
      Some (State d (site b 1498697),rest) /\
    InputReady f b sp jobs (used input) result d /\ BytesAt (dmem d) result input.
Proof.
  intros Low Base Top Code Space File Room First.
  assert (Limit : amount input < halfModulus).
  { unfold halfModulus, wordModulus in *. lia. }
  destruct (read_model f b sp jobs desc input Low Top File) as [Service Ended].
  assert (Closed : forall result, Finishes (closeSample b) f b sp jobs desc result input).
  { intros result out (_ & _ & _ & _ & _ & _ & Image) _.
    exists out,(site b 1499878). split; [split; reflexivity|]. split.
    - split.
      + split; [exact (fresh_ret _ _ _ File Image)|]. split; [reflexivity|].
        split; intros; reflexivity.
      + repeat split; reflexivity.
    - intros i I. reflexivity. }
  destruct (growing_input (sample b input) (resizeSample b) (closeSample b)
    f b sp jobs path desc cap ptr input sent bits Low Base Top Code Space Limit First
    (resize_model _ _ _ _ _ _ Low Top File Room) Service Ended Closed)
    as (result & out & rest & stop & p & d & Trace & Req & _ & Event & _ & _ & Run & Ready & Bytes).
  destruct Event as [_ Event]. cbn [machine] in Event. rewrite Event in Run.
  exists result,out,rest,d. exact (conj Trace (conj Req (conj Run (conj Ready Bytes)))).
Qed.

End X64MainGrowWitness.
Print Assumptions X64MainGrowWitness.resize_model X64MainGrowWitness.read_model
  X64MainGrowWitness.sample_input.
