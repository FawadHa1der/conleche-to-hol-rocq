(** Both paths use precisely these six mmap arguments. The only new
    local needed is the size word, eight bytes above the caller's RSP. *)
From Stdlib Require Import ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64MemoryFrames X64CallHoare
  X64ExecutionBound X64MainMoves X64PrintGuard X64ELFMapping X64OutputExecution
  X64OutputSteps X64OutputFrame X64OutputCalls X64MainLoop X64MainOpenReturn
  X64MainMapRoute X64MainCloseDecode X64MainClose X64MainRegionSetup
  AguaLPhysicalLayout AguaLPhysicalMemory.
Import X64Words X64 X64Memory X64MemoryFrames X64CallHoare X64ExecutionBound
  X64MainMoves X64PrintGuard X64ELFMapping X64OutputExecution X64OutputSteps
  X64OutputFrame X64OutputCalls X64MainLoop X64MainOpenReturn X64MainMapRoute
  X64MainCloseDecode X64MainClose X64MainRegionSetup AguaLPhysicalLayout AguaLPhysicalMemory.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64MainRegionCall.

Definition RegionRequest f b sp jobs size ptr out :=
  regs out RDI = W 0 /\ regs out RSI = W regionSize /\
  regs out RDX = W 3 /\ regs out RCX = W 16418 /\
  regs out R8 = W 4294967295 /\ regs out R9 = W 0 /\
  regs out R14 = size /\ regs out R15 = ptr /\ regs out RSP = address sp /\
  load 8 (dmem out) (regs out RSP) = Some (U (site b 1498738)) /\
  load 8 (dmem out) (address (sp+16)) = Some (U (W regionSize)) /\
  load 8 (dmem out) (address (sp+40)) = Some (U jobs) /\ ImageAt f b (dmem out).

Definition regionStores b sp m :=
  store 8 (store 8 m (address (sp+16)) (U (W regionSize)))
    (address sp) (U (site b 1498738)).

Local Opaque W U load store closeExecute.

Lemma apart_locals x y :
  Z.of_nat (x+8) < wordModulus -> Z.of_nat (y+8) < wordModulus ->
  (x+8 <= y \/ y+8 <= x)%nat -> DisjointWords (address x) (address y).
Proof.
  intros X Y Dist i j I J Eq. rewrite !address_offset in Eq.
  apply (f_equal U) in Eq. rewrite !address_value in Eq by lia. lia.
Qed.

Lemma args b d bits :
  let out := regionCall b (staged b d bits) (skip bits) in
  regs out RDI = W 0 /\ regs out RSI = W regionSize /\
  regs out RDX = W 3 /\ regs out RCX = W 16418 /\
  regs out R8 = W 4294967295 /\ regs out R9 = W 0 /\
  regs out R14 = regs d R14 /\ regs out R15 = regs d R15 /\ regs out RSP = callSP d.
Proof.
  cbn zeta. unfold regionCall. rewrite call_stack, !call_register by discriminate.
  unfold regionArgs, staged, firstArgs, narrowResult.
  cbn [regs setMem setReg setFlags]. repeat split; reflexivity.
Qed.

Theorem send f b sp jobs size ptr d bits :
  0 <= b -> 2642696+b <= Z.of_nat sp -> Z.of_nat (sp+48) < wordModulus ->
  SetupFile f -> InputReady f b sp jobs size ptr d ->
  (exists x, load 8 (dmem d) (address (sp+16)) = Some x) ->
  exists out, drive closeExecute 9 (State d (site b 1498697)) bits =
    Some (State out (site b 2633344),skip (skip bits)) /\
    RegionRequest f b sp jobs size ptr out /\ dmem out = regionStores b sp (dmem d).
Proof.
  intros Low Above Top File (Length & Ptr & Stack & Jobs & Image & Free) Room.
  pose proof (stack_slot sp d Stack) as Slot.
  assert (Where : sizeWord d = address (sp+16)).
  { unfold sizeWord. rewrite Stack, address_offset. apply (f_equal address). lia. }
  set (a := staged b d bits).
  assert (Spill : dmem a = store 8 (dmem d) (address (sp+16)) (U (W regionSize)))
    by (rewrite <- Where; reflexivity).
  assert (After : ImageAt f b (dmem a)).
  { rewrite Spill. apply keep_store; [exact Low|lia|lia|exact Image]. }
  assert (Live : Ready a).
  { change (exists x, load 8 (dmem a) (callSP d) = Some x).
    unfold Ready in Free. rewrite Slot in Free. rewrite Spill, Slot.
    rewrite store_preserves_disjoint_word; [exact Free|apply apart_locals; lia]. }
  assert (Store : dmem (regionCall b a (skip bits)) =
    store 8 (dmem a) (address sp) (U (site b 1498738))) by (rewrite <- Slot; reflexivity).
  destruct (setup_loaded _ _ _ Image File) as [Code SizeConst].
  rewrite <- Where in Room.
  pose proof (setup_run b d bits Code SizeConst Room) as First.
  pose proof (request_run b a (skip bits) (proj1 (setup_loaded _ _ _ After File)) Live) as Last.
  exists (regionCall b a (skip bits)). split.
  - exact (X64MainMoves.drive_more closeExecute 4 5 _ _ _ _ _ _ First Last).
  - split; [|rewrite Store, Spill; reflexivity].
    pose proof (args b d bits) as Args. cbn zeta in Args.
    rewrite Length, Ptr, Slot in Args.
    destruct Args as (A & N & C & D & E & F & G & H & I).
    split; [exact A|]. split; [exact N|]. split; [exact C|]. split; [exact D|].
    split; [exact E|]. split; [exact F|]. split; [exact G|]. split; [exact H|].
    split; [exact I|].
    split; [exact (@call_return_word (regionArgs a (skip bits)) (site b 1498738))|].
    split.
    + rewrite Store, store_preserves_disjoint_word by (apply apart_locals; lia).
      rewrite Spill. apply load_store_word.
    + split.
      * rewrite Store, store_preserves_disjoint_word by (apply apart_locals; lia).
        rewrite Spill, store_preserves_disjoint_word by (apply apart_locals; lia). exact Jobs.
      * rewrite Store. apply keep_store; [exact Low|exact Above|lia|exact After].
Qed.

End X64MainRegionCall.
Print Assumptions X64MainRegionCall.send.
