(** Successful buffered fallback through the close service's pre-RET
    state. The requested capacity is computed from the same fstat reply
    that provided the size word. The final pointer may differ after growth. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64SetupStoreBytes
  X64ExecutionBound X64PrintGuard X64OutputSteps X64MainTest32 X64MainMapRoute
  X64MainClose X64MainReadFallback X64MainReadSize X64MainReadMalloc X64MainReadNop
  X64MainReadEntry X64MainReadChain X64MainReadBytes X64MainReadLoop
  X64MainGrowCall X64MainGrowNext X64MainGrowLoop AguaLPhysicalLayout.
Import ListNotations X64Words X64 X64Memory X64SetupStoreBytes
  X64ExecutionBound X64PrintGuard X64OutputSteps X64MainTest32 X64MainMapRoute
  X64MainClose X64MainReadFallback X64MainReadSize X64MainReadMalloc X64MainReadNop
  X64MainReadEntry X64MainReadChain X64MainReadBytes X64MainReadLoop
  X64MainGrowCall X64MainGrowNext X64MainGrowLoop AguaLPhysicalLayout.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module X64MainReadComplete.

Definition Located b sp ptr input :=
  2642696+b <= U ptr /\ U ptr + amount input < Z.of_nat sp.

(** The last cursor, including the one reached after a final exact fill,
    still has room for a nonzero read request. *)
Lemma stream_location act grow f b sp mode desc cap ptr xs sent bits input result out rest :
  Stream act grow f b sp mode desc cap ptr xs sent bits input result out rest ->
  Located b sp result input.
Proof.
  intro Trace. induction Trace as
    [c a prefix readState bs reply q finish Ready Reply Run Write
    |c a prefix readState bs chunk reply q cap' ptr' next later fileBytes addr finish tail
      Ready Reply Pos Bound Step Sub IH].
  - destruct Ready as (_ & Base & Space & Fit). unfold Below in Space.
    split; [exact Base|lia].
  - exact IH.
Qed.

Definition Buffers (report alloc : Service) f b sp mode path desc :=
  forall stat reply p size req, SecondRequest f b sp mode path desc stat ->
    report (State stat (site b 2633328)) (State reply p) ->
    load 8 (dmem reply) (address (sp+240)) = Some (U size) ->
    let cap := wanted (low reply RAX) size in
    MallocRequest f b sp mode path desc cap req ->
    exists stop q, alloc (State req (site b 2633376)) (State stop q) /\
      MallocFrame b sp req stop q /\
      2642696+b <= U (regs stop RAX) /\ Below sp (regs stop RAX) cap.

Definition Closes (finish : CloseService) f b sp mode desc input :=
  forall result out, Located b sp result input ->
    CloseAtCall false f b sp mode desc (used input) result out ->
    BytesAt (dmem out) result input ->
    exists stop p, finish (State out (site b 2633360)) (State stop p) /\
      CloseFrame b sp out stop p /\ PrefixFrame result input (dmem out) (dmem stop) /\
      exists x, load 8 (dmem stop) (address (sp+16)) = Some x.

Definition ReadPath (report alloc : Service) act grow (finish : CloseService)
    f b sp mode path desc input d bits result out closed pc rest :=
  exists stat reply p size req stop q sent,
    let cap := wanted (low reply RAX) size in
    let ptr := regs stop RAX in
    drive readExecute 4 (State d (site b 1498498)) bits =
      Some (State stat (site b 2633328),bits) /\
    SecondRequest f b sp mode path desc stat /\
    report (State stat (site b 2633328)) (State reply p) /\
    BufferFrame b sp stat reply p /\
    load 8 (dmem reply) (address (sp+240)) = Some (U size) /\
    drive readExecute 10 (State reply p) bits =
      Some (State req (site b 2633376),twice bits) /\
    MallocRequest f b sp mode path desc cap req /\
    alloc (State req (site b 2633376)) (State stop q) /\
    MallocFrame b sp req stop q /\
    drive readExecute 14 (State stop q) (twice bits) =
      Some (State sent (site b 2633392),twice (twice bits)) /\
    FirstRead f b sp mode path desc cap ptr sent /\
    Stream act grow f b sp mode desc cap ptr [] sent (twice (twice bits)) input result out rest /\
    CloseAtCall false f b sp mode desc (used input) result out /\
    BytesAt (dmem out) result input /\
    finish (State out (site b 2633360)) (State closed pc) /\
    CloseFrame b sp out closed pc /\ PrefixFrame result input (dmem out) (dmem closed).

Local Opaque W U load store readExecute.

Theorem fallback_to_close report alloc act grow finish f b sp mode path desc m d bits input :
  0 <= b -> 2642696+b <= Z.of_nat sp -> Z.of_nat (sp+48) < wordModulus ->
  Fallback f b sp mode path desc m d -> ReadFile f -> GrowFile f ->
  amount input < halfModulus ->
  Reports report f b sp mode path desc -> Buffers report alloc f b sp mode path desc ->
  Feeds act f b sp mode desc input -> Eof act f b sp mode desc input ->
  Grows grow f b sp mode desc input -> Closes finish f b sp mode desc input ->
  exists result out closed pc rest,
    ReadPath report alloc act grow finish f b sp mode path desc input d bits result out closed pc rest /\
    Located b sp result input /\ BytesAt (dmem closed) result input /\
    CloseAtCall false f b sp mode desc (used input) result out /\
    CloseFrame b sp out closed pc /\
    exists x, load 8 (dmem closed) (address (sp+16)) = Some x.
Proof.
  intros Low Above Top FallbackAt (Code & SizeCode & StartCode & ReadCode) Loop
    Limit Stat Malloc Read Ended Resize Finish.
  destruct (fallback_request f b sp mode path desc m d bits Low Above Top Code FallbackAt)
    as (stat & Send & Args & _).
  destruct (Stat stat Args) as (reply & p & Event & Frame & Field).
  destruct (second_return f b sp mode path desc stat reply p bits Low Above Top SizeCode
    Args Frame Field) as (size & req & Access & ToMalloc & Request & _).
  destruct (Malloc stat reply p size req Args Event Access Request)
    as (stop & q & Alloc & Returned & Base & Space).
  assert (Nonzero : regs stop RAX <> W 0).
  { intro Null. rewrite Null, U_W in Base. change (2642696+b <= 0) in Base. lia. }
  set (cap := wanted (low reply RAX) size) in *.
  set (ptr := regs stop RAX) in *.
  destruct (proj2 (malloc_return f b sp mode path desc cap req stop q (twice bits)
    Low Above Top StartCode ReadCode Request Returned) Nonzero)
    as (sent & ToRead & First & _).
  assert (Start : X64MainGrowNext.Cursor f b sp mode desc cap ptr [] sent).
  { destruct First as (Initial & _ & _ & _ & Positive).
    split.
    - split; [exact Initial|]. intros [|i] x E; discriminate.
    - split; [exact Base|]. split; [exact Space|]. change (0 < U cap). lia. }
  destruct (consume_all act grow f b sp mode desc input Low Above Top Loop Resize Read Ended Limit
    (Datatypes.S (List.length input)) cap ptr [] input sent (twice (twice bits)) ltac:(lia) eq_refl Start)
    as (result & out & rest & Trace & Close & Bytes).
  pose proof (stream_location act grow f b sp mode desc cap ptr [] sent (twice (twice bits))
    input result out rest Trace) as LocatedAt.
  destruct (Finish result out LocatedAt Close Bytes)
    as (closed & pc & ServiceEnd & Saved & Same & Room).
  exists result,out,closed,pc,rest. split.
  - exists stat,reply,p,size,req,stop,q,sent. cbn zeta.
    split; [exact (lift_close _ _ _ _ Send)|]. split; [exact Args|].
    split; [exact Event|]. split; [exact Frame|]. split; [exact Access|].
    split; [exact (lift_close _ _ _ _ ToMalloc)|]. split; [exact Request|].
    split; [exact Alloc|]. split; [exact Returned|]. split; [exact ToRead|].
    split; [exact First|]. split; [exact Trace|]. split; [exact Close|].
    split; [exact Bytes|]. split; [exact ServiceEnd|]. exact (conj Saved Same).
  - split; [exact LocatedAt|]. split; [exact (frame_bytes _ _ _ _ Bytes Same)|].
    exact (conj Close (conj Saved Room)).
Qed.

End X64MainReadComplete.
Print Assumptions X64MainReadComplete.stream_location X64MainReadComplete.fallback_to_close.
