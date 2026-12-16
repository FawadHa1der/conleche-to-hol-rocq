(** Carry the outer reader's frame through a register-only fragment
    or a write to one of its writable locals. The block image and
    off-stack equality are maintained after each store. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64CheckAPinStart
  X64RomNameBytes X64RomNamesHead X64RomNameHead X64RomParentFrame
  X64RomParentSteps X64RomBlock X64PresizeGroups X64NanonPushFrame
  AguaLPhysicalLayout AguaLPhysicalMemory AguaLStatementPost AguaLPhysicalFrame
  AguaLStackOwnership AguaLCheckLoadedNanonPush AguaCheckerTable AguaCheckerInlinedData.
Import ListNotations X64Words X64 X64Memory X64CheckAPinStart
  X64RomNameBytes X64RomNamesHead X64RomNameHead X64RomParentFrame
  X64RomParentSteps X64RomBlock X64PresizeGroups X64NanonPushFrame
  AguaLPhysicalLayout AguaLPhysicalMemory AguaLStatementPost AguaLPhysicalFrame
  AguaLStackOwnership AguaLCheckLoadedNanonPush.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module X64RomBlockFrame.
Local Opaque load checkerTable nanonPushed AguaCheckerInlinedData0001.

Definition OffBlock c b G :=
  forall i, inside c i -> ~ InStack G (Z.to_nat (U (romNameOffset b i))).
Definition Preserves G d e :=
  forall q, ~ InStack G (Z.to_nat (U q)) -> dmem e q = dmem d q.
Definition OwnedSlot d j :=
  exists old, load 8 (dmem d) (offset (regs d RSP) (8*j)) = Some old.

Record Live c b G input pins origin start d : Prop := {
  live_parent : ParentFrame b G input pins origin d;
  live_image : BlockImage c b (dmem d);
  live_sp : regs d RSP = regs start RSP;
  live_keep : Preserves G start d
}.
Arguments live_parent {c b G input pins origin start d} _.
Arguments live_image {c b G input pins origin start d} _.
Arguments live_sp {c b G input pins origin start d} _.
Arguments live_keep {c b G input pins origin start d} _.

Lemma live_start {c b G input pins origin d} :
  ParentFrame b G input pins origin d -> BlockImage c b (dmem d) ->
  Live c b G input pins origin d d.
Proof.
  intros F Image. constructor; [exact F|exact Image|reflexivity|intros q Off; reflexivity].
Qed.

Lemma live_same {c b G input pins origin start d} e :
  Live c b G input pins origin start d -> Unchanged d e ->
  Live c b G input pins origin start e.
Proof.
  intros [[Mem Bounds SP Table Fuel Vec Keep Old First Tag Ret] Image Stack Same]
    [M V P F T]. constructor.
  - constructor.
    + now rewrite M.
    + unfold FrameBounds, frameTop. rewrite P. exact Bounds.
    + now rewrite P.
    + now rewrite T.
    + now rewrite F.
    + now rewrite V.
    + unfold Kept. rewrite M. exact Keep.
    + now rewrite M.
    + unfold NameSlot. rewrite M, P. exact First.
    + unfold NameSlot. rewrite M, P. exact Tag.
    + unfold NameSlot. rewrite M, P. exact Ret.
  - now rewrite M.
  - now rewrite P.
  - intros q Off. rewrite M. exact (Same q Off).
Qed.

Record FrameAccess c b G : Prop := {
  wb_layout : LayoutOk G;
  wb_parent : ParentOffStack b G;
  wb_off : OffBlock c b G
}.

Lemma live_store {c b G input pins origin start d} j v :
  FrameAccess c b G -> Live c b G input pins origin start d ->
  (2 <= j < 14)%nat ->
  OwnedSlot d j /\ Live c b G input pins origin start (pinWrite d (8*j) v) /\
  NameSlot (pinWrite d (8*j) v) j v.
Proof.
  intros [Layout Old Off] [F Image SP Same] J.
  destruct (parent_store b G input pins origin d j v Layout Old F J) as [Owned [Frame Keep]].
  split; [exact Owned|]. split; [|exact (name_slot_store d j v)].
  constructor.
  - exact Frame.
  - apply (block_frame Image). intros i I. exact (Keep _ (Off i I)).
  - exact SP.
  - intros q Safe. exact (eq_trans (Keep q Safe) (Same q Safe)).
Qed.

End X64RomBlockFrame.
