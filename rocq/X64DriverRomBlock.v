(** Package the same driver requirements used by checker_to_rom_word
    once. Compose arbitrary later blocks without hiding or replacing
    the existing driver prefix or changing its bitstream. *)
From Stdlib Require Import Strings.String Lists.List Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64Abi
  X64DeclineUnified X64DriverModeBytes X64SetupGuardBytes X64SetupStoreBytes
  X64SetupStoreSequence X64SetupStoreDriver X64SetupTailBytes X64CheckerStoreImage
  X64CheckerTrampoline X64CheckerDispatch X64CheckModeBytes X64CheckModeFrame
  X64CheckModeEntry X64CheckACapBytes X64DriverCapCall X64CapELF X64DriverCapReturn
  X64CheckAPinBytes X64DriverPinStart X64PresizeBodyBytes X64PresizeState
  X64InternCallBytes X64DriverInternCall X64InternEntryBytes X64RomNamesBytes
  X64DriverRomNames X64RomNameBytes X64DriverAnonymous X64InternNanonBytes
  X64InternNanonHead X64DriverNanonFind X64NanonFindBytes X64NanonFindHead
  X64NanonFindMiss AguaL AguaLPhysicalLayout AguaLStackOwnership AguaLAbiLayout
  AguaLAbiCall AguaLCheckLoadedPresize AguaLCheckLoadedNanonFind AguaCheckerTable AguaCheckerAbi
  AguaCheckerInlinedData AguaCheckerInlinedProgram X64DriverNanonMiss
  X64ExecutionBound X64NumericExecution X64NanonResumeNumeric
  X64NanonPersistentCall AguaLCheckLoadedNanonPush X64DriverNanonPush
  X64MainMoves X64CheckerSetup X64PresizeMemory X64PresizeReads
  X64NanonPushBytes X64NanonPushFrame X64NanonPushReturn X64NanonPushRun
  AguaLTable AguaLTableFacts AguaLProtectedMemory X64DriverNanonReturn
  X64NanonEpilogueFrame X64NanonEpilogue.
Import ListNotations X64Words X64 X64Memory X64Abi
  X64DeclineUnified X64DriverModeBytes X64SetupGuardBytes X64SetupStoreBytes
  X64SetupStoreSequence X64SetupStoreDriver X64SetupTailBytes X64CheckerStoreImage
  X64CheckerTrampoline X64CheckerDispatch X64CheckModeBytes X64CheckModeFrame
  X64CheckModeEntry X64CheckACapBytes X64DriverCapCall X64CapELF X64DriverCapReturn
  X64CheckAPinBytes X64DriverPinStart X64PresizeBodyBytes X64PresizeState
  X64InternCallBytes X64DriverInternCall X64InternEntryBytes X64RomNamesBytes
  X64DriverRomNames X64RomNameBytes X64DriverAnonymous X64InternNanonBytes
  X64InternNanonHead X64DriverNanonFind X64NanonFindBytes X64NanonFindHead
  X64NanonFindMiss AguaLPhysicalLayout AguaLStackOwnership AguaLAbiLayout
  AguaLAbiCall AguaLCheckLoadedPresize AguaLCheckLoadedNanonFind X64DriverNanonMiss
  X64ExecutionBound X64NumericExecution X64NanonResumeNumeric
  X64NanonPersistentCall AguaLCheckLoadedNanonPush X64DriverNanonPush
  X64MainMoves X64CheckerSetup X64PresizeMemory X64PresizeReads
  X64NanonPushBytes X64NanonPushFrame X64NanonPushReturn X64NanonPushRun
  AguaLTable AguaLTableFacts AguaLProtectedMemory X64DriverNanonReturn
  X64NanonEpilogueFrame X64NanonEpilogue.
From ConLeche Require Import AguaLCheckLoadedChild X64InternEntrySteps X64FirstRomName X64RomNameDispatch
  X64DriverAnonymousReturn X64RomChildBytes X64RomChildFrame X64RomChildReturn.
Import AguaLCheckLoadedChild X64InternEntrySteps X64FirstRomName X64RomNameDispatch
  X64DriverAnonymousReturn X64RomChildBytes X64RomChildFrame X64RomChildReturn.
From ConLeche Require Import AguaLStatementPost AguaLPhysicalFrame
  X64DriverRomChild X64RomParentBytes X64RomParentFrame X64RomParentSteps.
Import AguaLStatementPost AguaLPhysicalFrame
  X64DriverRomChild X64RomParentBytes X64RomParentFrame X64RomParentSteps.
From ConLeche Require Import X64DriverRomParent X64RomWordBytes X64RomWordLoad X64RomWordSteps.
Import X64DriverRomParent X64RomWordBytes X64RomWordLoad X64RomWordSteps.
From ConLeche Require Import X64DriverRomWord X64RomBlock X64RomBlockFrame.
Import X64DriverRomWord X64RomBlock X64RomBlockFrame.
Open Scope string_scope.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module X64DriverRomBlock.
Local Opaque Nat.pow abiSlot abiStack abiNeed checkerTable checkerGroups sequenceBytes
  AguaCheckerInlinedData0001 AguaCheckerInlinedProgram presized nanonPushed romNameRun internNanonRun nanonFindRun.


Definition ReaderInputs b d target base size ip pp sp input pins extra :=
  AbiCall base size ip pp sp input pins target d /\
  driverNeed <= Z.of_nat size /\
  Z.of_nat (List.length input) < halfModulus /\
  Z.of_nat (List.length pins) < halfModulus /\
  RomNamesFits b /\ CodeImage b (dmem d) /\ ModeImage b (dmem d) /\
  GuardImage b (dmem d) /\
  BytesAt (dmem d) (guardPC b 39) (sequenceBytes checkerGroups ++ tailBytes) /\
  CodePlacement b base size sp checkerGroups tailBytes /\
  BytesAt (dmem d) (enterPC b) dispatchBytes /\
  DispatchPlacement b base size sp /\
  CheckModeImage b (dmem d) /\ ModeCodeOutside b base size sp /\
  CapImage b (dmem d) /\ CapPlacement b base size sp /\
  BytesAt (dmem d) (capPC b) (map B capELFOctets) /\ BodyPlacement b base size sp /\
  PinImage b (dmem d) /\ PinPlacement b base size sp /\
  pins = AguaCheckerInlinedData0001 ++ extra /\
  TotalImage b (dmem d) /\ TotalPlacement b base size sp /\
  InternImage b (dmem d) /\ InternPlacement b base size sp /\
  InternEntryImage b (dmem d) /\ InternEntryPlacement b base size sp /\
  RomNamesImage b (dmem d) /\ RomNamesPlacement b base size sp /\
  RomNameImage b (dmem d) /\ ReaderPlacement b base size sp /\
  InternNanonImage b (dmem d) /\ NanonPlacement b base size sp /\
  NanonFindImage b (dmem d) /\ NanonFindPlacement b base size sp /\
  PushImage b (dmem d) /\ PushPlacement b base size sp /\
  ChildTail b (dmem d) /\ ChildTailPlacement b base size sp /\
  ParentImage b (dmem d) /\ ParentPlacement b base size sp /\
  WordImage b (dmem d) /\ WordPlacement b base size sp.

Definition BlockPlacement c b base size sp :=
  forall i, inside c i -> CodeOutside base size sp (romNameOffset b i).
Definition Installed c b d base size sp :=
  BlockImage c b (dmem d) /\ BlockPlacement c b base size sp.

Definition AfterWord := data -> state -> Prop.
Definition Suffix := state -> state -> state -> state -> Bits -> state -> Bits -> Prop.
Definition AtWord b G input pins := NumericWord b G input pins.

Definition ThroughBlock b d G base size sp input pins (P : Suffix) (Q : state -> Prop) :=
  ThroughMiss b d G base size sp input pins (fun y =>
    forall bits, exists w r t v rest, P w r t y bits v rest /\
      (forall q, CodeOutside base size sp q -> dmem (machine v) q = dmem d q) /\ Q v).

Record SuffixFacts G n (P : Suffix) (R : AfterWord) : Prop := {
  facts : forall w r t y bits u mid, P w r t y bits u mid ->
    drive numericExecute n y bits = Some (u,mid) /\ R (machine w) u /\
    U (regs (machine u) RSP) - Z.of_nat (stackLow G) = 1073741544
}.

Record Extended G n k (P : Suffix) (R : AfterWord) w r t y bits v rest : Prop := {
  ext_drive : drive numericExecute (n+k) y bits = Some (v,rest);
  ext_boundary : exists u mid, P w r t y bits u mid /\ drive numericExecute k u mid = Some (v,rest);
  ext_result : R (machine w) v;
  ext_stack : U (regs (machine v) RSP) - Z.of_nat (stackLow G) = 1073741544
}.

Lemma extended_facts G n k P R :
  SuffixFacts G (n+k) (Extended G n k P R) R.
Proof.
  constructor. intros w r t y bits v rest [Drive Bound Result Stack].
  exact (conj Drive (conj Result Stack)).
Qed.

Lemma word_facts b G input pins :
  SuffixFacts G 124 (AtWord b G input pins) (WordResult b G input pins).
Proof.
  constructor. intros w r t y bits v rest [Drive Bound Result Addr Stack].
  exact (conj Drive (conj Result Stack)).
Qed.

Record ReaderContext b d G base size sp input pins extra : Prop := {
  ctx_layout : LayoutOk G;
  ctx_table : layoutTable G = checkerTable;
  ctx_pins : pins = AguaCheckerInlinedData0001 ++ extra;
  ctx_fits : RomNameFits b;
  ctx_parent : ParentOffStack b G;
  ctx_off : forall q, CodeOutside base size sp q -> ~ InStack G (Z.to_nat (U q));
  ctx_word : ThroughBlock b d G base size sp input pins (AtWord b G input pins) (fun _ => True)
}.

Lemma reader_context {b d target base size ip pp sp input pins extra} :
  ReaderInputs b d target base size ip pp sp input pins extra ->
  ReaderContext b d (abiLayout checkerTable base ip (List.length input) pp (List.length pins))
    base size sp input pins extra.
Proof.
  intros H. unfold ReaderInputs in H.
  destruct H as (Call & Size & Input & Pins & Fits & Code & Mode & Guard & Stores & Placement &
    Loaded & Dispatch & Image & OutsideMode & CapBytes & Place & Body & FitsBody & PinBytes &
    PinPlace & Equal & Future & Separated & Next & PlaceNext & Entry & EntryPlace & Names &
    NamesPlace & Bytes & Safe & AnonImage & AnonPlace & ProbeImage & ProbePlace & NewImage &
    NewPlace & Tail & TailPlace & Segment & PlaceSegment & WordCode & WordPlace).
  constructor.
  - exact (checker_trampoline_layout d target base size ip pp sp input pins Call Size).
  - reflexivity.
  - exact Equal.
  - exact (rom_name_fits b Fits).
  - intros i I. exact (body_off_stack d target base size ip pp sp input pins _ Call Size
      (PlaceSegment i I)).
  - intros q Out. exact (body_off_stack d target base size ip pp sp input pins q Call Size Out).
  - exact (checker_to_rom_word b d target base size ip pp sp input pins extra
      Call Size Input Pins Fits Code Mode Guard Stores Placement Loaded Dispatch Image OutsideMode
      CapBytes Place Body FitsBody PinBytes PinPlace Equal Future Separated Next PlaceNext Entry
      EntryPlace Names NamesPlace Bytes Safe AnonImage AnonPlace ProbeImage ProbePlace NewImage NewPlace
      Tail TailPlace Segment PlaceSegment WordCode WordPlace (fun _ => True)
      (fun _ _ _ _ _ _ _ _ _ => I)).
Qed.

Definition Executes c b G (R S : AfterWord) k :=
  forall origin u, R origin u -> BlockImage c b (dmem (machine u)) ->
  forall bits, exists v rest, drive numericExecute k u bits = Some (v,rest) /\
    S origin v /\ regs (machine v) RSP = regs (machine u) RSP /\
    Preserves G (machine u) (machine v).

Theorem append_block {b d G base size sp input pins extra c n k P R S} :
  ReaderContext b d G base size sp input pins extra ->
  Installed c b d base size sp -> SuffixFacts G n P R ->
  ThroughBlock b d G base size sp input pins P (fun _ => True) ->
  (FrameAccess c b G -> layoutTable G = checkerTable -> pins = AguaCheckerInlinedData0001 ++ extra ->
    Executes c b G R S k) ->
  forall Q : state -> Prop,
  (forall w r t y bits v rest, Extended G n k P S w r t y bits v rest ->
    (forall q, CodeOutside base size sp q -> dmem (machine v) q = dmem d q) -> Q v) ->
  ThroughBlock b d G base size sp input pins (Extended G n k P S) Q.
Proof.
  intros [Layout Table Match Fits Parent Off Word] [Image Place] [Facts] Prefix Run Q Continue.
  assert (Write : FrameAccess c b G).
  { constructor; [exact Layout|exact Parent|]. intros i I. exact (Off _ (Place i I)). }
  unfold ThroughBlock in Prefix |- *.
  eapply (map_miss b d G base size sp input pins); [|exact Prefix].
  intros w0 r0 t0 x y _ _ _ _ _ Before bits.
  destruct (Before bits) as [w [r [t [u [mid [Prior [Saved _]]]]]]].
  destruct (Facts w r t y bits u mid Prior) as [Drive [Result Stack]].
  assert (Loaded : BlockImage c b (dmem (machine u))).
  { apply (block_frame Image). intros i I. exact (Saved _ (Place i I)). }
  destruct (Run Write Table Match (machine w) u Result Loaded mid)
    as [v [rest [Last [After [SP Keep]]]]].
  assert (Done : Extended G n k P S w r t y bits v rest).
  { constructor.
    - exact (drive_more numericExecute n k y bits u mid v rest Drive Last).
    - exists u,mid. exact (conj Prior Last).
    - exact After.
    - rewrite SP. exact Stack. }
  assert (Kept : forall q, CodeOutside base size sp q -> dmem (machine v) q = dmem d q).
  { intros q Out. exact (eq_trans (Keep q (Off q Out)) (Saved q Out)). }
  exists w,r,t,v,rest. exact (conj Done (conj Kept (Continue w r t y bits v rest Done Kept))).
Qed.

End X64DriverRomBlock.
