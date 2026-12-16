(** From a successful region allocation through all 180 hint requests.
    The service is an explicit relation from the PLT entry to a state
    before RET. It may clobber caller-saved registers. No assumption
    about the integer result is needed. The CALLs, RETs, and branches
    remain actual decoded machine steps. *)
From Stdlib Require Import ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64MemoryFrames X64CallHoare
  X64SetupStoreBytes X64ExecutionBound X64ELFMapping X64OutputSteps X64OutputFrame
  X64OutputBytes X64OutputReturn X64OutputServiceRet X64PrintGuard X64CallerSelect
  X64MainCalleeSaves X64MainAdvise X64MainAdvance X64MainLoop X64MainLoopEntry
  X64MainLoopChain AguaLPhysicalLayout AguaLPhysicalMemory AguaLStackFrames.
Import X64Words X64 X64Memory X64MemoryFrames X64CallHoare X64SetupStoreBytes
  X64ExecutionBound X64ELFMapping X64OutputSteps X64OutputFrame X64OutputBytes
  X64OutputReturn X64OutputServiceRet X64PrintGuard X64CallerSelect
  X64MainCalleeSaves X64MainAdvise X64MainAdvance X64MainLoop X64MainLoopEntry
  X64MainLoopChain AguaLPhysicalLayout AguaLPhysicalMemory AguaLStackFrames.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64MainLoopRun.

Definition Body := state -> state -> Prop.
Definition Returns (act : Body) f b base :=
  forall i prior out, 0 <= i < 180 -> ImageAt f b (dmem out) -> Request b base i prior out ->
    exists d p, act (State out (site b 2633440)) (State d p) /\
      BytesAt (dmem d) p returnAccept /\
      regs d RSP = regs out RSP /\ Nonvolatile (regs out) d /\ dmem d = dmem out.

(** At every return the only memory we allow to differ from the
    pre-loop state is the one shared CALL slot below the local frame. *)
Definition Kept prior d :=
  regs d RSP = regs prior RSP /\
  regs d R14 = regs prior R14 /\ regs d R15 = regs prior R15 /\
  forall q, (forall j, (j < 8)%nat -> q <> offset (callSP prior) j) ->
    dmem d q = dmem prior q.

Lemma chain before middle after :
  Kept before middle -> Kept middle after -> Kept before after.
Proof.
  intros (SP & A & B & Mem) (Next & C & D & More).
  split; [exact (eq_trans Next SP)|]. split; [exact (eq_trans C A)|].
  split; [exact (eq_trans D B)|]. intros q Other.
  rewrite More; [exact (Mem q Other)|]. unfold callSP. rewrite SP. exact Other.
Qed.

Definition Live f b sp d :=
  ImageAt f b (dmem d) /\ callSP d = address sp /\ Space d.

Definition Popped (act : Body) b out bits d :=
  exists stop, act (State out (site b 2633440)) stop /\
    BytesAt (dmem (machine stop)) (pc stop) returnAccept /\
    drive loopExecute 1 stop bits = Some (State d (site b 1498869),bits).

Local Opaque W U loopExecute add sub.

Lemma pop_request act f b sp base i prior out bits :
  0 <= b -> 2642696+b <= Z.of_nat sp -> Z.of_nat (sp+8) < wordModulus ->
  Returns act f b base -> Live f b sp prior -> 0 <= i < 180 ->
  Request b base i prior out ->
  exists d, Popped act b out bits d /\ Cursor base i d /\
    Live f b sp d /\ Kept prior d /\ hi d = hi out.
Proof.
  intros Low Above Fit Service (Image & SlotAt & _) Index Args.
  pose proof Args as Original.
  destruct Args as (_ & [Stride [First [High Count]]] & _ & _ & _ & Push &
    Left & Right & Return & Write).
  assert (Loaded : ImageAt f b (dmem out)).
  { rewrite Write, SlotAt. exact (keep_store f b _ sp _ Low Above Fit Image). }
  destruct (Service i prior out Index Loaded Original)
    as (stop & p & Foreign & Ret & Head & Saved & Memory).
  destruct Saved as (BX & R12eq & R13eq & R14eq & R15eq & BP).
  assert (Read : load 8 (dmem stop) (regs stop RSP) = Some (U (site b 1498869)))
    by (rewrite Head, Memory; exact Return).
  assert (Restored : regs (retData stop) RSP = regs prior RSP).
  { change (add (regs stop RSP) (W 8) = regs prior RSP).
    rewrite Head, Push. apply sub_add_restore. }
  assert (SP : callSP (retData stop) = callSP prior)
    by (unfold callSP; rewrite Restored; reflexivity).
  assert (Store : dmem (retData stop) =
    store 8 (dmem prior) (callSP prior) (U (site b 1498869)))
    by exact (eq_trans Memory Write).
  exists (retData stop). split.
  - exists (State stop p). split; [exact Foreign|]. split; [exact Ret|].
    exact (lift_plt _ _ _ _ (execute_ret stop p _ Ret Read bits)).
  - split.
    + exact (conj (eq_trans R12eq Stride) (conj (eq_trans BX First)
        (conj (eq_trans R13eq High) (eq_trans BP Count)))).
    + split.
      * split.
        -- change (ImageAt f b (dmem stop)). rewrite Memory. exact Loaded.
        -- split; [exact (eq_trans SP SlotAt)|].
           unfold Space. rewrite Store, SP. exists (U (site b 1498869)). apply load_store_word.
      * split.
        -- split; [exact Restored|]. split; [exact (eq_trans R14eq Left)|].
           split; [exact (eq_trans R15eq Right)|]. intros q Outside.
           rewrite Store. apply store_word_frame. exact Outside.
        -- change (hi stop = hi out). unfold hi.
           now rewrite R13eq.
Qed.

(** A test witness for the service premise. Redirect the PLT entry to
    the C3 at the end of the accept path without executing that path.
    This relation has no madvise semantics. *)
Definition redirect b (s t : state) :=
  pc s = site b 2633440 /\ t = State (machine s) (site b 1499878).

Lemma returns_example f b base :
  FileAt f 1495782 returnAccept -> Returns (redirect b) f b base.
Proof.
  intros Code i prior out _ Image _.
  exists out,(site b 1499878). split; [split; reflexivity|].
  split.
  - refine (to_bytes f b (dmem out) 1499878 1495782 returnAccept Image Code _).
    intros j Bound. cbn [returnAccept List.length] in Bound. unfold Offsets. lia.
  - split; [reflexivity|]. split; [unfold Nonvolatile; repeat split; reflexivity|reflexivity].
Qed.

(** The index is the number of services, including the current one.
    Each successor uses the very same return state for the next CALL,
    and the two nondeterministic AF choices are consumed in order. *)
Inductive Visits (act : Body) (b base : Z) :
    nat -> Z -> data -> data -> Bits -> data -> Bits -> Prop :=
| Finish : forall prior out bits d final,
    Request b base 179 prior out ->
    Popped act b out bits d ->
    drive loopExecute 5 (State d (site b 1498869)) bits =
      Some (State final (site b 1498871),bits) ->
    Visits act b base 1 179 prior out bits final bits
| More : forall n i prior out bits d next final rest,
    Request b base i prior out ->
    Popped act b out bits d ->
    drive loopExecute 14 (State d (site b 1498869)) bits =
      Some (State next (site b 2633440),skip (skip bits)) ->
    U (lo next) > U (hi out) ->
    Visits act b base n (i+1) d next (skip (skip bits)) final rest ->
    Visits act b base (Datatypes.S n) i prior out bits final rest.

Lemma visit act f b sp base :
  0 <= b -> 2642696+b <= Z.of_nat sp -> Z.of_nat (sp+8) < wordModulus ->
  fits base -> BodyFile f -> Returns act f b base ->
  forall n i prior out bits, 0 <= i -> i + Z.of_nat n = 179 ->
  Live f b sp prior -> Request b base i prior out ->
  exists final rest, Visits act b base (Datatypes.S n) i prior out bits final rest /\
    regs final RBP = W 0 /\ Live f b sp final /\ Kept prior final.
Proof.
  intros Low Above Top Fit Code Service n. induction n as [|n IH];
    intros i prior out bits Min EndAt Ready Args.
  - assert (Last : i = 179) by lia. subst i.
    destruct (pop_request act f b sp base 179 prior out bits Low Above Top
      Service Ready ltac:(lia) Args) as (d & Ret & CursorAt & [Image [Pos Free]] & Keep & _).
    destruct (X64MainLoopChain.last f b base d bits Image Code CursorAt)
      as (Run & Zero & SP & First & Second & Mem).
    exists (advanced d),bits. split; [exact (Finish act b base prior out bits d _ Args Ret Run)|].
    split; [exact Zero|]. split; [exact (conj Image (conj Pos Free))|].
    exact Keep.
  - destruct (pop_request act f b sp base i prior out bits Low Above Top
      Service Ready ltac:(lia) Args) as (d & Ret & CursorAt & LiveAt & Keep & Same).
    destruct (X64MainLoopChain.later f b base i d bits Fit (proj1 LiveAt)
      Code ltac:(lia) CursorAt (proj2 (proj2 LiveAt))) as (next & Run & Req & Gap).
    rewrite Same in Gap.
    destruct (IH (i+1) d next (skip (skip bits)) ltac:(lia) ltac:(lia) LiveAt Req)
      as (final & rest & Steps & Zero & Final & Tail).
    exists final,rest. split.
    + exact (More act b base _ i prior out bits d next final rest Args Ret Run Gap Steps).
    + exact (conj Zero (conj Final (chain prior d final Keep Tail))).
Qed.

Theorem all_slots act f b sp base d bits :
  0 <= b -> 2642696+b <= Z.of_nat sp -> Z.of_nat (sp+8) < wordModulus ->
  fits base -> EntryFile f -> BodyFile f -> Returns act f b base ->
  Live f b sp d -> Slot d 0 (W base) ->
  exists out final rest,
    drive loopExecute 23 (State d (site b 1498752)) bits =
      Some (State out (site b 2633440),skip (skip (skip bits))) /\
    Visits act b base 180 0 d out (skip (skip (skip bits))) final rest /\
    regs final RBP = W 0 /\ Live f b sp final /\ Kept d final.
Proof.
  intros Low Above Top Fit Entry Code Service Ready Region.
  destruct (X64MainLoopChain.first f b base d bits Fit (proj1 Ready)
    Entry Code Region (proj2 (proj2 Ready))) as (out & Run & Req).
  destruct (visit act f b sp base Low Above Top Fit Code Service
    179%nat 0 d out (skip (skip (skip bits))) ltac:(lia) eq_refl Ready Req)
    as (final & rest & Steps & Post).
  exists out,final,rest. exact (conj Run (conj Steps Post)).
Qed.

End X64MainLoopRun.
Print Assumptions X64MainLoopRun.returns_example X64MainLoopRun.all_slots.
