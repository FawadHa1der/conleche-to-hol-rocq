(** Byte preservation between the close return and checker entry.
    The mapper may modify memory outside the buffer. Its return selects
    the region base. Every intervening main write is to a stack slot. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64MemoryFrames X64CallHoare X64SetupStoreBytes
  X64ExecutionBound X64PrintGuard X64ELFMapping X64ELFMainCall X64OutputSteps
  X64CallerExecution X64MainLoop X64MainLoopEntry X64MainLoopChain X64MainLoopRun
  X64MainCloseDecode X64MainClose X64MainReadNop X64MainReadBytes
  X64MainRegionSetup X64MainRegionCall X64MainRegionReturn X64MainRegionDispatch
  X64MainRegionChain X64MainReadComplete AguaLPhysicalLayout AguaLPhysicalMemory.
Import ListNotations X64Words X64 X64Memory X64MemoryFrames X64CallHoare X64SetupStoreBytes
  X64ExecutionBound X64PrintGuard X64ELFMapping X64ELFMainCall X64OutputSteps
  X64CallerExecution X64MainLoop X64MainLoopEntry X64MainLoopChain X64MainLoopRun
  X64MainCloseDecode X64MainClose X64MainReadNop X64MainReadBytes
  X64MainRegionSetup X64MainRegionCall X64MainRegionReturn X64MainRegionDispatch
  X64MainRegionChain X64MainReadComplete AguaLPhysicalLayout AguaLPhysicalMemory.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64MainRegionInput.

Definition RegionCode f := SetupFile f /\ FileAt f 1494642 resultText /\
  EntryFile f /\ BodyFile f /\ CallerFile f.

(** The returned region is separate from both stack and input. Its
    contents are unspecified. The preserved prefix is a memory-to-memory
    frame, not a copy of the expected result. *)
Definition Layout b sp ptr input base :=
  2642696+b <= base /\ base + regionSize <= Z.of_nat sp /\
  (base + regionSize <= U ptr \/ U ptr + amount input <= base).

Definition Maps (mapper : Body) f b sp mode input :=
  forall ptr req, Located b sp ptr input ->
    RegionRequest f b sp mode (used input) ptr req ->
    BytesAt (dmem req) ptr input ->
    exists reply q base, mapper (State req (site b 2633344)) (State reply q) /\
      RegionFrame b sp req reply q /\ regs reply RAX = W base /\
      Layout b sp ptr input base /\
      PrefixFrame ptr input (dmem req) (dmem reply).

Definition Hints (advice : Body) f b sp input :=
  forall ptr base, Located b sp ptr input -> Layout b sp ptr input base ->
    Returns advice f b base.

Local Opaque W U load store readExecute closeExecute.

Lemma outside_call sp ptr input i :
  Z.of_nat (sp+8) < wordModulus -> U ptr + amount input < Z.of_nat sp ->
  (i < List.length input)%nat ->
  forall j, (j < 8)%nat -> offset ptr i <> offset (address sp) j.
Proof.
  intros Top Gap Inside j J. rewrite address_offset.
  intro Same. apply (f_equal U) in Same.
  unfold amount in Gap. pose proof (U_range ptr).
  unfold offset in Same. rewrite U_W, Z.mod_small, address_value in Same by lia. lia.
Qed.

Lemma stack_bytes sp ptr input m v :
  Z.of_nat (sp+8) < wordModulus -> U ptr + amount input < Z.of_nat sp ->
  BytesAt m ptr input -> BytesAt (store 8 m (address sp) (U v)) ptr input.
Proof.
  intros Top Gap Read. apply (frame_bytes _ _ _ _ Read).
  intros i I. apply store_word_frame. exact (outside_call sp ptr input i Top Gap I).
Qed.

Lemma stores_bytes b sp ptr input m :
  Z.of_nat (sp+48) < wordModulus -> Located b sp ptr input ->
  BytesAt m ptr input -> BytesAt (regionStores b sp m) ptr input.
Proof.
  intros Top [_ Gap] Bytes. unfold regionStores.
  apply stack_bytes; [lia|exact Gap|]. apply stack_bytes; [lia|lia|exact Bytes].
Qed.

Lemma hints_bytes sp ptr input d final :
  Z.of_nat (sp+48) < wordModulus -> U ptr + amount input < Z.of_nat sp ->
  callSP d = address sp -> Kept d final ->
  BytesAt (dmem d) ptr input -> BytesAt (dmem final) ptr input.
Proof.
  intros Top Gap Pos (_ & _ & _ & Same) Read. apply (frame_bytes _ _ _ _ Read).
  intros i I. apply Same. rewrite Pos. exact (outside_call sp ptr input i ltac:(lia) Gap I).
Qed.

(** The region_slots result omits the base store. Obtain that very store
    from region_return by determinism of the same four decoded steps. *)
Lemma base_store f b sp mode ptr input req reply q bits d :
  0 <= b -> 2642696+b <= Z.of_nat sp -> Z.of_nat (sp+48) < wordModulus ->
  FileAt f 1494642 resultText -> RegionRequest f b sp mode (used input) ptr req ->
  RegionFrame b sp req reply q ->
  drive closeExecute 4 (State reply q) bits = Some (State d (site b 1498752),bits) ->
  dmem d = store 8 (dmem reply) (address (sp+8)) (U (regs reply RAX)).
Proof.
  intros Low Above Top File Args Frame Run.
  destruct (region_return f b sp mode (used input) ptr req reply q bits
    Low Above Top File Args Frame) as (actual & Trace & _ & Write).
  rewrite Run in Trace.
  assert (Same : d = actual) by
    exact (f_equal (fun x : option (state * Bits) =>
      match x with Some (s,_) => machine s | None => d end) Trace).
  rewrite Same. exact Write.
Qed.

Definition Issue b sp mode ptr input base final bits entry :=
  let serial := jobs mode <? 2 in
  let target := if serial then returnPC b else site b 1498924 in
  drive readExecute (if serial then 10%nat else 12%nat) (State final (site b 1498871)) bits =
    Some (State entry (if serial then startPC b else site b 1500476),bits) /\
  CallArgs b sp mode (used input) ptr (W base) target entry /\
  dmem entry = store 8 (dmem final) (address sp) (U target).

Lemma issue_bytes b sp mode ptr input base final bits entry :
  Z.of_nat (sp+48) < wordModulus -> U ptr + amount input < Z.of_nat sp ->
  BytesAt (dmem final) ptr input -> Issue b sp mode ptr input base final bits entry ->
  BytesAt (dmem entry) ptr input.
Proof.
  intros Top Gap Bytes (_ & _ & Write). rewrite Write.
  apply stack_bytes; [lia|exact Gap|exact Bytes].
Qed.

Definition RegionPath (mapper advice : Body) f b sp mode ptr input closed pc bits base entry :=
  let after := skip (skip bits) in
  let hints := skip (skip (skip after)) in
  exists req reply q d first final rest,
    drive readExecute 10 (State closed pc) bits =
      Some (State req (site b 2633344),after) /\
    RegionRequest f b sp mode (used input) ptr req /\
    dmem req = regionStores b sp (dmem closed) /\
    mapper (State req (site b 2633344)) (State reply q) /\
    RegionFrame b sp req reply q /\ regs reply RAX = W base /\
    drive readExecute 4 (State reply q) after = Some (State d (site b 1498752),after) /\
    LoopInput f b sp mode (used input) ptr (W base) d /\
    drive readExecute 23 (State d (site b 1498752)) after =
      Some (State first (site b 2633440),hints) /\
    Visits advice b base 180 0 d first hints final rest /\
    Kept d final /\ Issue b sp mode ptr input base final rest entry /\
    BytesAt (dmem req) ptr input /\ PrefixFrame ptr input (dmem req) (dmem reply) /\
    BytesAt (dmem d) ptr input /\ BytesAt (dmem final) ptr input.

Theorem from_buffer mapper advice f b sp mode desc ptr input out closed pc bits :
  0 <= b -> 2642696+b <= Z.of_nat sp -> Z.of_nat (sp+48) < wordModulus ->
  RegionCode f -> Located b sp ptr input -> BytesAt (dmem closed) ptr input ->
  CloseAtCall false f b sp mode desc (used input) ptr out ->
  CloseFrame b sp out closed pc ->
  (exists x, load 8 (dmem closed) (address (sp+16)) = Some x) ->
  Maps mapper f b sp mode input -> Hints advice f b sp input ->
  exists base entry, RegionPath mapper advice f b sp mode ptr input closed pc bits base entry /\
    Layout b sp ptr input base /\ BytesAt (dmem entry) ptr input.
Proof.
  intros Low Above Top (Setup & File & Entry & Loop & Caller) Loc Bytes Close Frame Room Alloc Advise.
  assert (Slots : CloseRoom false f b sp closed) by (split; [discriminate|exact Room]).
  destruct (from_close false f b sp mode desc (used input) ptr out closed pc bits
    Low Above Top Close Frame Slots Setup) as (req & Run & Args & Stores).
  change (dmem req = regionStores b sp (dmem closed)) in Stores.
  assert (Sent : BytesAt (dmem req) ptr input).
  { rewrite Stores. exact (stores_bytes b sp ptr input (dmem closed) Top Loc Bytes). }
  destruct (Alloc ptr req Loc Args Sent) as (reply & q & base & Event & Preserved & Base & Where & Same).
  assert (Fits : fits base) by (destruct Where as [Bottom [Bound _]]; unfold fits; lia).
  set (after := skip (skip bits)).
  destruct (region_slots advice f b sp mode (used input) ptr req reply q after base
    Low Above Top File Args Preserved Base Fits Entry Loop (Advise ptr base Loc Where))
    as (d & first & final & rest & Ret & Input & First & VisitsAll & _ & LiveFinal & Keep).
  pose proof (base_store f b sp mode ptr input req reply q after d
    Low Above Top File Args Preserved Ret) as Write.
  pose proof (proj2 Loc) as Gap.
  assert (AtLoop : BytesAt (dmem d) ptr input).
  { rewrite Write. apply stack_bytes; [lia|lia|exact (frame_bytes _ _ _ _ Sent Same)]. }
  assert (Pos : callSP d = address sp) by exact (proj1 (proj2 (proj1 (proj2 Input)))).
  pose proof (hints_bytes sp ptr input d final Top Gap Pos Keep AtLoop) as AtFinal.
  destruct (dispatch f b sp mode (used input) ptr (W base) d final rest
    Top Caller Input LiveFinal Keep) as [Serial Phase].
  assert (Call : exists entry, Issue b sp mode ptr input base final rest entry).
  { unfold Issue. cbn zeta. destruct (jobs mode <? 2) eqn:Small.
    - apply Z.ltb_lt in Small. destruct (Serial Small) as (entry & Go & Registers & Push).
      exists entry. exact (conj (lift_close _ _ _ _ Go) (conj Registers Push)).
    - apply Z.ltb_ge in Small. destruct (Phase Small) as (entry & Go & Registers & Push).
      exists entry. exact (conj (lift_close _ _ _ _ Go) (conj Registers Push)). }
  destruct Call as [entry Go]. exists base,entry. split.
  - unfold RegionPath. cbn zeta. exists req,reply,q,d,first,final,rest.
    split; [exact (lift_close _ _ _ _ Run)|]. split; [exact Args|]. split; [exact Stores|].
    split; [exact Event|]. split; [exact Preserved|]. split; [exact Base|].
    split; [exact (lift_close _ _ _ _ Ret)|]. split; [exact Input|].
    split; [exact (lift_close _ _ _ _ First)|]. split; [exact VisitsAll|]. split; [exact Keep|].
    split; [exact Go|]. exact (conj Sent (conj Same (conj AtLoop AtFinal))).
  - split; [exact Where|]. exact (issue_bytes _ _ _ _ _ _ _ _ _ Top Gap AtFinal Go).
Qed.

End X64MainRegionInput.
Print Assumptions X64MainRegionInput.base_store X64MainRegionInput.from_buffer.
