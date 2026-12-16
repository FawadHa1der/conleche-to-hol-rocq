(** The fallback and region traces share the same close-service reply
    and unconsumed bit stream. Expose the original input at RDI/RSI of
    the serial checker or phase A entry, before the callee runs. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64SetupStoreBytes X64ExecutionBound
  X64ELFMainCall X64OutputSteps X64CallerExecution X64MainLoop X64MainMapRoute
  X64MainReadChain X64MainReadBytes X64MainGrowCall X64MainGrowNext X64MainGrowLoop
  X64MainRegionDispatch X64MainReadComplete X64MainRegionInput.
Import ListNotations X64Words X64 X64SetupStoreBytes X64ExecutionBound
  X64ELFMainCall X64OutputSteps X64CallerExecution X64MainLoop X64MainMapRoute
  X64MainReadChain X64MainReadBytes X64MainGrowCall X64MainGrowNext X64MainGrowLoop
  X64MainRegionDispatch X64MainReadComplete X64MainRegionInput.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64MainBufferedCall.

Definition EntryInput b sp mode ptr input base entry :=
  CallArgs b sp mode (used input) ptr (W base)
    (if jobs mode <? 2 then returnPC b else site b 1498924) entry /\
  BytesAt (dmem entry) (regs entry RDI) input /\
  U (regs entry RSI) = amount input.

Local Opaque W U.

Lemma at_call mapper advice f b sp mode ptr input closed pc bits base entry :
  amount input < halfModulus ->
  RegionPath mapper advice f b sp mode ptr input closed pc bits base entry ->
  BytesAt (dmem entry) ptr input ->
  EntryInput b sp mode ptr input base entry.
Proof.
  intros Limit Trace Bytes.
  unfold RegionPath in Trace. cbn zeta in Trace.
  destruct Trace as (req & reply & q & d & first & final & rest &
    _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Call & _).
  unfold Issue in Call. cbn zeta in Call. destruct Call as [_ [Args _]].
  split; [exact Args|]. destruct Args as (Ptr & Len & _).
  rewrite Ptr, Len. split; [exact Bytes|].
  apply used_exact. unfold halfModulus, wordModulus in *. lia.
Qed.

Theorem fallback_to_checker report alloc act grow finish mapper advice
    f b sp mode path desc m d bits input :
  0 <= b -> 2642696+b <= Z.of_nat sp -> Z.of_nat (sp+48) < wordModulus ->
  Fallback f b sp mode path desc m d ->
  ReadFile f -> GrowFile f -> RegionCode f -> amount input < halfModulus ->
  Reports report f b sp mode path desc -> Buffers report alloc f b sp mode path desc ->
  Feeds act f b sp mode desc input -> Eof act f b sp mode desc input ->
  Grows grow f b sp mode desc input -> Closes finish f b sp mode desc input ->
  Maps mapper f b sp mode input -> Hints advice f b sp input ->
  exists ptr out closed pc rest base entry,
    ReadPath report alloc act grow finish f b sp mode path desc input d bits ptr out closed pc rest /\
    RegionPath mapper advice f b sp mode ptr input closed pc rest base entry /\
    Located b sp ptr input /\ Layout b sp ptr input base /\
    BytesAt (dmem closed) ptr input /\ BytesAt (dmem entry) ptr input /\
    EntryInput b sp mode ptr input base entry.
Proof.
  intros Low Above Top Start BeginCode GrowCode Region Limit
    Report Allocate Read Ended Resize Finish Mapper Advise.
  destruct (fallback_to_close report alloc act grow finish f b sp mode path desc m d bits input
    Low Above Top Start BeginCode GrowCode Limit Report Allocate Read Ended Resize Finish)
    as (ptr & out & closed & pc & rest & Prefix & Loc & Bytes & Close & Frame & Room).
  destruct (from_buffer mapper advice f b sp mode desc ptr input out closed pc rest
    Low Above Top Region Loc Bytes Close Frame Room Mapper Advise)
    as (base & entry & Tail & Where & Exact).
  exists ptr,out,closed,pc,rest,base,entry.
  split; [exact Prefix|]. split; [exact Tail|]. split; [exact Loc|].
  split; [exact Where|]. split; [exact Bytes|]. split; [exact Exact|].
  exact (at_call mapper advice f b sp mode ptr input closed pc rest base entry Limit Tail Exact).
Qed.

End X64MainBufferedCall.
Print Assumptions X64MainBufferedCall.at_call X64MainBufferedCall.fallback_to_checker.
