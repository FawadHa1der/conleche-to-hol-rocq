(** Compose the two input paths with the region request, a successful
    region service, the 180 hint visits, and the actual checker CALL.
    Foreign code is an explicit relation at each service boundary.
    This gives argument registers and machine traces, not a claim
    about the contents or ownership of either returned buffer. *)
From Stdlib Require Import ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64ExecutionBound X64MainMoves
  X64PrintGuard X64ELFMapping X64ELFMainCall X64OutputSteps X64CallerExecution
  X64MainLoop X64MainLoopEntry X64MainLoopChain X64MainLoopRun X64MainCloseDecode
  X64MainClose X64MainRegionSetup X64MainRegionCall X64MainRegionReturn
  X64MainRegionDispatch AguaLPhysicalLayout.
Import X64Words X64 X64Memory X64ExecutionBound X64MainMoves X64PrintGuard
  X64ELFMapping X64ELFMainCall X64OutputSteps X64CallerExecution X64MainLoop
  X64MainLoopEntry X64MainLoopChain X64MainLoopRun X64MainCloseDecode X64MainClose
  X64MainRegionSetup X64MainRegionCall X64MainRegionReturn X64MainRegionDispatch
  AguaLPhysicalLayout.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64MainRegionChain.

Definition closeLength (mapped : bool) := ((if mapped then 3 else 1)+9)%nat.

Definition CloseRoom mapped f b sp stop :=
  (mapped = true -> FileAt f 1494390 exitText /\ exists x, dmem stop (indicator b) = Some x) /\
  exists x, load 8 (dmem stop) (address (sp+16)) = Some x.

Local Opaque W U load store closeExecute.

Theorem from_close mapped f b sp mode desc size ptr sent stop p bits :
  0 <= b -> 2642696+b <= Z.of_nat sp -> Z.of_nat (sp+48) < wordModulus ->
  CloseAtCall mapped f b sp mode desc size ptr sent -> CloseFrame b sp sent stop p ->
  CloseRoom mapped f b sp stop -> SetupFile f ->
  exists req, drive closeExecute (closeLength mapped) (State stop p) bits =
    Some (State req (site b 2633344),skip (skip bits)) /\
    RegionRequest f b sp mode size ptr req /\
    dmem req = regionStores b sp (resultMem mapped b (dmem stop)).
Proof.
  intros Low Above Top Close Frame [Mark Room] Setup.
  destruct (close_return mapped f b sp mode desc size ptr sent stop p bits
    Low Above Top Close Frame Mark) as (d & Run & Input & Memory & _).
  assert (LiveSize : exists x, load 8 (dmem d) (address (sp+16)) = Some x).
  { rewrite Memory. destruct mapped; cbn [resultMem].
    - rewrite (mark_stack b (dmem stop) sp 16 Low Above Top ltac:(lia)). exact Room.
    - exact Room. }
  destruct (X64MainRegionCall.send f b sp mode size ptr d bits Low Above Top Setup Input LiveSize)
    as (req & Steps & Args & Write).
  exists req. split.
  - exact (X64MainMoves.drive_more closeExecute (if mapped then 3%nat else 1%nat) 9
      _ _ _ _ _ _ Run Steps).
  - split; [exact Args|]. rewrite Write, Memory. reflexivity.
Qed.

(** A service hypothesis is conditional on the exact machine request.
    It need only provide one successful invocation and pre-RET frame.
    No assumption about the checker result occurs in the interface. *)
Definition Allocates (alloc : Body) f b sp mode size ptr base :=
  forall req, RegionRequest f b sp mode size ptr req ->
    exists reply pc, alloc (State req (site b 2633344)) (State reply pc) /\
      RegionFrame b sp req reply pc /\ regs reply RAX = W base.

Definition Issued b sp mode size ptr base final rest :=
  (jobs mode < 2 /\
    exists entry, drive closeExecute 10 (State final (site b 1498871)) rest =
      Some (State entry (startPC b),rest) /\
      CallArgs b sp mode size ptr (W base) (returnPC b) entry /\
      dmem entry = store 8 (dmem final) (address sp) (U (returnPC b))) \/
  (2 <= jobs mode /\
    exists entry, drive closeExecute 12 (State final (site b 1498871)) rest =
      Some (State entry (site b 1500476),rest) /\
      CallArgs b sp mode size ptr (W base) (site b 1498924) entry /\
      dmem entry = store 8 (dmem final) (address sp) (U (site b 1498924))).

Theorem to_checker mapped alloc act f b sp mode desc size ptr sent stop p bits base :
  0 <= b -> 2642696+b <= Z.of_nat sp -> Z.of_nat (sp+48) < wordModulus ->
  CloseAtCall mapped f b sp mode desc size ptr sent -> CloseFrame b sp sent stop p ->
  CloseRoom mapped f b sp stop -> SetupFile f -> FileAt f 1494642 resultText ->
  EntryFile f -> BodyFile f -> CallerFile f ->
  Allocates alloc f b sp mode size ptr base -> fits base -> Returns act f b base ->
  let after := skip (skip bits) in
  let hints := skip (skip (skip after)) in
  exists req reply q d first final rest,
    drive closeExecute (closeLength mapped) (State stop p) bits =
      Some (State req (site b 2633344),after) /\
    RegionRequest f b sp mode size ptr req /\
    dmem req = regionStores b sp (resultMem mapped b (dmem stop)) /\
    alloc (State req (site b 2633344)) (State reply q) /\
    RegionFrame b sp req reply q /\ regs reply RAX = W base /\
    drive closeExecute 4 (State reply q) after = Some (State d (site b 1498752),after) /\
    LoopInput f b sp mode size ptr (W base) d /\
    drive closeExecute 23 (State d (site b 1498752)) after =
      Some (State first (site b 2633440),hints) /\
    Visits act b base 180 0 d first hints final rest /\
    Kept d final /\ Issued b sp mode size ptr base final rest.
Proof.
  intros Low Above Top Close Frame Room Setup Result Entry BodyCode Caller
    Allocate Fits Service after hints.
  destruct (from_close mapped f b sp mode desc size ptr sent stop p bits
    Low Above Top Close Frame Room Setup) as (req & Run & Args & Write).
  destruct (Allocate req Args) as (reply & q & Event & Preserved & Base).
  destruct (region_slots act f b sp mode size ptr req reply q after base
    Low Above Top Result Args Preserved Base Fits Entry BodyCode Service)
    as (d & first & final & rest & Ret & Input & First & AllHints & _ & LiveFinal & Keep).
  destruct (dispatch f b sp mode size ptr (W base) d final rest Top Caller Input LiveFinal Keep)
    as [Serial Phase].
  exists req,reply,q,d,first,final,rest.
  split; [exact Run|]. split; [exact Args|]. split; [exact Write|].
  split; [exact Event|]. split; [exact Preserved|]. split; [exact Base|].
  split; [exact Ret|]. split; [exact Input|]. split; [exact First|].
  split; [exact AllHints|]. split; [exact Keep|].
  destruct (Z.lt_ge_cases (jobs mode) 2) as [Few|Many].
  - left. exact (conj Few (Serial Few)).
  - right. exact (conj Many (Phase Many)).
Qed.

End X64MainRegionChain.
Print Assumptions X64MainRegionChain.from_close X64MainRegionChain.to_checker.
