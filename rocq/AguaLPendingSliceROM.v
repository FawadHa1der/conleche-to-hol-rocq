(** rom_name can recursively allocate before reading its next string.
    rom_levels can allocate while parsing the spine of levels.  Check
    the cursor at the actual nested allocator, not before parsing. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLAbiLayout AguaLBceLoads
  AguaLArenaPool AguaLProtectedControlCell AguaLFrontIdGet AguaLInlineBody
  AguaLPendingDriver AguaLPendingLqPath AguaLPendingScratchPool
  AguaLPendingPinPool AguaLPendingPinStack AguaLPendingPinAllocate AguaLPendingPinReach
  AguaLPendingSliceRows AguaLPendingSliceIntern AguaLPendingSliceTrace
  AguaLPendingSliceBypass AguaLPendingSliceOwners AguaLPendingSliceCursor
  AguaLPendingSliceProducers AguaLPendingSliceHandoff
  AguaCheckerSourceProgram AguaCheckerSourcePart045.
Import ListNotations X64Words AguaL AguaLAbiLayout AguaLBceLoads
  AguaLArenaPool AguaLProtectedControlCell AguaLFrontIdGet
  AguaLPendingDriver AguaLPendingLqPath AguaLPendingScratchPool
  AguaLPendingSliceRows AguaLPendingSliceIntern AguaLPendingSliceTrace
  AguaLPendingSliceBypass AguaLPendingSliceOwners AguaLPendingSliceCursor
  AguaLPendingSliceProducers AguaLPendingSliceHandoff.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingSliceROM.
Local Notation P := AguaCheckerSourceProgram.

Definition allocator name := String.eqb name "rom_put" || String.eqb name "stk_pool".
Definition rom name := String.eqb name "rom_name" || String.eqb name "rom_levels".
Definition capture a b :=
  match a with
  | Call [j] name args =>
      allocator name && Nat.eqb (List.length args) 2 && follows j false b
  | _ => false
  end.
Fixpoint seek c :=
  match c with
  | Seq a b => seek a && (seek b || capture a b)
  | Ite _ a b => seek a && seek b
  | _ => silent c
  end.
Lemma flag : ControlClosed (W 1) allocator P.
Proof. apply control_program_closed. vm_compute. reflexivity. Qed.
Lemma names : seek (body AguaCheckerSourceFn1456) = true.
Proof. reflexivity. Qed.
Lemma levels : seek (body AguaCheckerSourceFn1452) = true.
Proof. reflexivity. Qed.

Local Opaque AguaCheckerSourceProgram abiFuelM W U exec invoke.
Lemma pinned owner fd :
  rom owner = true -> lookup P owner = Some fd -> seek (body fd) = true.
Proof.
  unfold rom. intros Chosen Find. apply orb_true_iff in Chosen as [Same|Same];
    apply String.eqb_eq in Same; subst owner.
  - rewrite AguaLPendingPinReach.rom_name_code in Find.
    injection Find as Eq. subst fd. exact names.
  - rewrite AguaLPendingPinReach.rom_levels_code in Find.
    injection Find as Eq. subst fd. exact levels.
Qed.
Lemma allocation k f x n s vs t :
  allocator f = true -> invoke P (exec P k) f [x;n] s = Ok (vs,t) ->
  (exists fd, lookup P f = Some fd) /\ vs = [poolTop (heap s)].
Proof.
  unfold allocator. intros Chosen Run. apply orb_true_iff in Chosen as [Same|Same];
    apply String.eqb_eq in Same; subst f.
  - split; [eexists;exact AguaLPendingPinPool.put_code|].
    exact (proj1 (AguaLPendingPinAllocate.put _ _ _ _ _ _ Run)).
  - split; [eexists;exact AguaLPendingPinStack.stack_code|].
    exact (proj1 (AguaLPendingPinAllocate.stack _ _ _ _ _ _ Run)).
Qed.
Lemma capture_at input pins owner k a b s t :
  AtEntries input pins allocator -> capture a b = true ->
  site abiFuelM (loaded input pins) owner (Datatypes.S k) a s ->
  step P (exec P k) a s = Ok (Normal,t) -> Verified (Datatypes.S k) b t.
Proof.
  intros Entries Check Path Run.
  destruct a as [|x e|a i e|a i e|a d|cond a d|cond a|
    |es|ys f args|e|g e|a tier i e|d i src r n|d i src r n|x src i e classes|a tier i e];
    cbn [capture] in Check; try discriminate Check.
  destruct ys as [|j [|y ys]]; try discriminate Check.
  apply andb_true_iff in Check as [Pair Suffix]. apply andb_true_iff in Pair as [Src Count].
  apply Nat.eqb_eq in Count. cbn [step] in Run.
  destruct (bind_ok Run) as [values [Args More]].
  destruct (bind_ok More) as [[vs mid] [CallAt Done]].
  rewrite <- (@AguaLInlineBody.eval_args_length args s values Args) in Count.
  destruct values as [|x [|n [|z values]]]; try discriminate Count.
  destruct (allocation _ _ _ _ _ _ _ Src CallAt) as [[fd Code] Returned].
  pose proof (Entries f fd k [x;n] (heap s) Src Code
    (@Descend "check_a" abiFuelM [W 0] (loaded input pins)
      owner k [j] f args s [x;n] fd Path Args Code)) as Cur.
  assert (Same : Flag (heap mid) = Flag (heap s)).
  { exact (call_control_preserved _ _ P k _ _ _ _ _ flag Src CallAt). }
  injection Done as Last. subst t vs.
  apply (follow (Datatypes.S k) j false b _ Suffix).
  unfold Saved. cbn [heap locals addr setLocs setLoc hd tl]. rewrite Nat.eqb_refl,Same.
  exact Cur.
Qed.

Lemma reached input pins owner k c s :
  AtEntries input pins allocator ->
  site abiFuelM (loaded input pins) owner k c s ->
  rom owner = true -> seek c = true \/ Verified k c s.
Proof.
  intros Entries Path. unfold site in Path.
  induction Path as
    [fd Lookup
    |owner k c d s Parent IH
    |owner k c d s mid Parent IH Prefix
    |owner k test c d s b Parent IH Test
    |owner k test c s Parent IH Test
    |owner k test c s mid Parent IH Test Prefix
    |owner k outputs name args s values fd Parent IH Args Lookup]; intro Chosen.
  - discriminate Chosen.
  - destruct (IH Chosen) as [Search|Good].
    + cbn [seek] in Search. apply andb_true_iff in Search as [A _]. left. exact A.
    + right. exact (proj1 Good).
  - destruct (IH Chosen) as [Search|Good].
    + cbn [seek] in Search. apply andb_true_iff in Search as [_ Next].
      apply orb_true_iff in Next as [Continue|Capture]; [left;exact Continue|].
      right. exact (capture_at input pins owner k c d s mid Entries Capture
        (@First "check_a" abiFuelM [W 0] (loaded input pins) owner k c d s Parent) Prefix).
    + right. exact (proj2 Good mid Prefix).
  - destruct (IH Chosen) as [Search|Good].
    + cbn [seek] in Search. apply andb_true_iff in Search as [A B].
      left. destruct b; assumption.
    + right. destruct b; [exact (proj1 Good)|exact (proj2 Good)].
  - right. apply quiet. destruct (IH Chosen) as [Search|Good]; [exact Search|exact Good].
  - destruct (IH Chosen) as [Search|Good]; [left;exact Search|right;exact Good].
  - left. exact (pinned _ _ Chosen Lookup).
Qed.
Definition entries f := selected f || allocator f.
Definition accounted f := selected f || rom f.
Theorem remaining input pins m :
  AtEntries input pins entries -> Rest input pins m accounted -> Remaining input pins m.
Proof.
  intros Entries Other.
  assert (AtSelected : AtEntries input pins selected).
  { intros owner fd k xs h Pick Find Path.
    refine (Entries owner fd k xs h _ Find Path).
    unfold entries. rewrite Pick. reflexivity. }
  assert (AtAllocator : AtEntries input pins allocator).
  { intros owner fd k xs h Pick Find Path.
    refine (Entries owner fd k xs h _ Find Path).
    unfold entries. rewrite Pick,orb_true_r. reflexivity. }
  refine (AguaLPendingSliceProducers.remaining input pins m AtSelected _).
  intros owner k outputs f name writer prefix args s replies t i o n
    Row PlaceAt Allowed Open NotSelected Path Args Run New.
  destruct (rom owner) eqn:Owner.
  - destruct (reached _ _ _ _ _ _ AtAllocator Path Owner) as [Search|Good].
    + destruct PlaceAt; discriminate Search.
    + pose proof (front_id_ld64 _ _ _ _ (proj1 (proj2 (proj2 New)))) as Off.
      left. destruct PlaceAt; exact (Good _ Args Off).
  - assert (NotAccounted : accounted owner = false) by
      (unfold accounted; rewrite NotSelected,Owner; reflexivity).
    exact (Other _ _ _ _ _ _ _ _ _ _ _ _ _ _ Row PlaceAt Allowed Open NotAccounted Path Args Run New).
Qed.
Theorem ready input pins m n :
  Handoff input pins m n -> AtEntries input pins entries -> Rest input pins m accounted -> Ready m.
Proof.
  intros Hand At Other.
  exact (AguaLPendingSliceOwners.ready _ _ _ _ Hand (remaining _ _ _ At Other)).
Qed.
End AguaLPendingSliceROM.
Print Assumptions AguaLPendingSliceROM.flag AguaLPendingSliceROM.pinned
  AguaLPendingSliceROM.capture_at AguaLPendingSliceROM.reached
  AguaLPendingSliceROM.remaining AguaLPendingSliceROM.ready.
