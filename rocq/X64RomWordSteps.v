(** Save the loaded word in scratch slot 7 and local 4, then use the
    original outer tag from slot 1 to select the tag-one continuation. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64MemoryFrames
  X64CheckAPinStart X64PinReads X64RomNamesHead X64RomNameBytes X64RomNameHead
  X64RomNameTag X64RomParentFrame X64RomParentSteps X64RomWordBytes X64RomWordLoad
  X64NanonResumeNumeric X64NumericExecution X64ExecutionBound
  AguaL AguaLCompilerLeaf AguaLPhysicalLayout AguaLPhysicalMemory
  AguaLStatementPost AguaLPhysicalFrame AguaLStackOwnership
  AguaLAbiInitialHeap AguaLCheckLoadedNanonPush AguaCheckerInlinedData AguaCheckerTable.
Import ListNotations X64Words X64 X64Memory X64MemoryFrames
  X64CheckAPinStart X64PinReads X64RomNamesHead X64RomNameBytes X64RomNameHead
  X64RomNameTag X64RomParentFrame X64RomParentSteps X64RomWordBytes X64RomWordLoad
  X64NanonResumeNumeric X64NumericExecution X64ExecutionBound
  AguaLCompilerLeaf AguaLPhysicalLayout AguaLPhysicalMemory
  AguaLStatementPost AguaLPhysicalFrame AguaLStackOwnership
  AguaLAbiInitialHeap AguaLCheckLoadedNanonPush.
Open Scope string_scope.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module X64RomWordSteps.
Local Lemma tag_done (Q : X64.state -> Prop) s : Q s -> resume 0 Q s.
Proof. exact (fun H => H). Qed.
Local Opaque resume X64.store load checkerTable nanonPushed AguaCheckerInlinedData0001.

Definition WordOffStack b G :=
  forall i, WordRange i -> ~ InStack G (Z.to_nat (U (romNameOffset b i))).

Definition wordScratch d := pinWrite d 56 (W 2).
Definition reloaded d := setReg (wordScratch d) RAX (W 2).
Definition wordLocal d := pinWrite (reloaded d) 32 (W 2).
Definition testedTag d := setFlags (wordLocal d) (subFlags (W 1) (W 1) (sub (W 1) (W 1))).
Definition wordState b d := State (testedTag d) (romNameOffset b 279).

Lemma word_sp56 d : addr d (slot RSP 56) = offset (regs d RSP) 56.
Proof. exact (pin_sp_address d 56). Qed.
Lemma word_sp32 d : addr d (slot RSP 32) = offset (regs d RSP) 32.
Proof. exact (pin_sp_address d 32). Qed.

Local Lemma owned32 d :
  (exists old, load 8 (dmem d) (offset (regs d RSP) 32) = Some old) <->
  (exists old, load 8 (dmem (setReg d RAX (W 2)))
    (offset (regs (setReg d RAX (W 2)) RSP) 32) = Some old).
Proof. split; exact (fun H => H). Qed.

Local Lemma rax_slot d i v :
  NameSlot d i v -> NameSlot (setReg d RAX (W 2)) i v.
Proof. exact (fun H => H). Qed.

Local Definition tagFlags := subFlags (W 1) (W 1) (sub (W 1) (W 1)).

Local Lemma tag_steps b (Q : X64.state -> Prop) z :
  WordImage b (dmem z) -> NameSlot z 1 (W 1) ->
  Q (State (setFlags z tagFlags) (romNameOffset b 279)) ->
  resume 2 Q (State z (romNameOffset b 267)).
Proof.
  intros Z Tag Next.
  refine (word_step b 1%nat Q z _ _ _ _ (op_267 b) Z _).
  cbn [interp readRM]. apply readMem_wp. exists (U (W 1)).
  split; [rewrite name_sp8; exact Tag|]. rewrite W_U. cbn [readOp All].
  refine (word_step b 0%nat Q (setFlags z tagFlags) _ _ _ _ (op_273 b) Z _).
  cbn [interp]. change (test CNE (status (setFlags z tagFlags))) with false.
  cbn [All]. apply tag_done. exact Next.
Qed.

Lemma spill_steps b d :
  WordImage b (dmem d) -> regs d RAX = W 2 ->
  (exists old, load 8 (dmem d) (offset (regs d RSP) 56) = Some old) ->
  let x := wordScratch d in
  WordImage b (dmem x) -> NameSlot x 7 (W 2) ->
  (exists old, load 8 (dmem x) (offset (regs x RSP) 32) = Some old) ->
  let z := wordLocal d in
  WordImage b (dmem z) -> NameSlot z 1 (W 1) ->
  resume 5 (fun s => s = wordState b d) (State d (romNameOffset b 252)).
Proof.
  intros Image Two Own56 x X Scratch Own32 z Z Tag.
  refine (word_step b 4%nat (fun s => s = wordState b d) d _ _ _ _ (op_252 b) Image _).
  cbn [interp readOp]. rewrite readReg64, Two. cbn [writeRM]. rewrite word_sp56.
  apply writeMem_wp. split; [exact Own56|].
  refine (word_step b 3%nat (fun s => s = wordState b d) x _ _ _ _ (op_257 b) X _).
  cbn [interp readOp readRM]. apply readMem_wp. exists (U (W 2)).
  split; [rewrite word_sp56; exact Scratch|]. rewrite W_U, writeReg64. cbn [All].
  refine (word_step b 2%nat (fun s => s = wordState b d) (reloaded d) _ _ _ _ (op_262 b) X _).
  cbn [interp readOp]. rewrite readReg64. cbn [writeRM]. rewrite word_sp32.
  apply writeMem_wp. split; [exact (proj1 (owned32 x) Own32)|].
  exact (tag_steps b (fun s => s = wordState b d) z Z Tag eq_refl).
Qed.

Local Lemma flagged_slot d i v f :
  NameSlot d i v -> NameSlot (setFlags d f) i v.
Proof. exact (fun H => H). Qed.

Local Opaque NameSlot pinWrite.

Lemma saved_slot d i v :
  (i <= 14)%nat -> i <> 7%nat -> i <> 4%nat ->
  NameSlot d i v -> NameSlot (testedTag d) i v.
Proof.
  intros Bound Not7 Not4 Slot.
  pose proof (reader_slot_other d 7 i (W 2) v ltac:(lia) Bound ltac:(lia) Slot) as S.
  pose proof (reader_slot_other (reloaded d) 4 i (W 2) v ltac:(lia) Bound ltac:(lia)
    (rax_slot (wordScratch d) i v S)) as L.
  exact (flagged_slot (wordLocal d) i v tagFlags L).
Qed.

Local Transparent NameSlot pinWrite.

Record WordResult b G input pins origin v : Prop := {
  wr_pc : pc v = romNameOffset b 279;
  wr_frame : ParentFrame b G input pins origin (machine v);
  wr_image : WordImage b (dmem (machine v));
  wr_handle : NameSlot (machine v) 2 (W 0);
  wr_cursor : NameSlot (machine v) 3 (W 2);
  wr_index : NameSlot (machine v) 6 (W 2);
  wr_scratch : NameSlot (machine v) 7 (W 2);
  wr_local : NameSlot (machine v) 4 (W 2);
  wr_acc : regs (machine v) RAX = W 2;
  wr_next : regs (machine v) RDI = W 2;
  wr_base : regs (machine v) RCX = pinBase G;
  wr_last : regs (machine v) RDX = lastStart (address (List.length pins));
  wr_length : 10 <= U (address (List.length pins));
  wr_source : AguaL.ld8x8 (nanonPushed input pins) (AguaL.ArrBytes pinsArray) (W 2) =
    AguaL.Ok (regs (machine v) RAX)
}.

Local Lemma word_chain z x a q :
  dmem z q = dmem (setReg x RAX (W 2)) q -> dmem x q = dmem a q ->
  dmem (setFlags z (subFlags (W 1) (W 1) (sub (W 1) (W 1)))) q = dmem a q.
Proof.
  intros Z X. change (dmem z q = dmem x q) in Z.
  exact (eq_trans Z X).
Qed.

Local Lemma flagged_image b d f :
  WordImage b (dmem d) -> WordImage b (dmem (setFlags d f)).
Proof. exact (fun H => H). Qed.

Local Lemma loaded_slot d limit base i v :
  NameSlot d i v -> NameSlot (loadedWord d limit base) i v.
Proof. exact (fun H => H). Qed.

Local Lemma reloaded_image b G x z :
  WordOffStack b G -> WordImage b (dmem x) ->
  (forall q, ~ InStack G (Z.to_nat (U q)) ->
     dmem z q = dmem (setReg x RAX (W 2)) q) ->
  WordImage b (dmem z).
Proof.
  intros Apart Image Same. apply (word_image_frame b _ _ Image).
  intros i Range. exact (Same _ (Apart i Range)).
Qed.

Theorem read_word b G input pins extra origin u :
  LayoutOk G -> layoutTable G = checkerTable ->
  pins = AguaCheckerInlinedData0001 ++ extra ->
  ParentOffStack b G -> WordOffStack b G ->
  ParentResult b G input pins origin u -> WordImage b (dmem (machine u)) ->
  forall bits, exists v rest, drive numericExecute 14 u bits = Some (v,rest) /\
    WordResult b G input pins origin v /\
    regs (machine v) RSP = regs (machine u) RSP /\
    (forall q, ~ InStack G (Z.to_nat (U q)) -> dmem (machine v) q = dmem (machine u) q).
Proof.
  intros Layout Table Match OldApart Apart Result Image bits.
  pose (d := machine u). pose (limit := address (List.length pins)).
  pose (a := loadedWord d limit (pinBase G)). pose (x := wordScratch a).
  pose (r := reloaded a). pose (z := wordLocal a).
  pose proof (pr_frame _ _ _ _ _ _ Result) as F.
  pose proof (pf_memory _ _ _ _ _ _ F) as M.
  destruct (parent_length b G input pins extra origin d Layout Table Match F) as [Length Fit].
  pose proof (reader_base_address G (nanonPushed input pins) d Table M
    (pf_table _ _ _ _ _ _ F)) as Base.
  pose proof (physical_word G input pins extra d Table M Match) as Read.
  pose proof (loaded_frame b G input pins origin d limit (pinBase G) F) as A.
  destruct (parent_store b G input pins origin a 7 (W 2) Layout OldApart A ltac:(lia))
    as [Own56 [X Same56]].
  assert (Code56 : WordImage b (dmem x)).
  { apply (word_image_frame b _ _ Image). intros i Range. exact (Same56 _ (Apart i Range)). }
  pose proof (parent_rax b G input pins origin x (W 2) X) as R.
  destruct (parent_store b G input pins origin r 4 (W 2) Layout OldApart R ltac:(lia))
    as [Own32 [Z Same32]].
  pose proof (reloaded_image b G x z Apart Code56 Same32) as Code32.
  assert (Scratch : NameSlot x 7 (W 2)) by exact (name_slot_store a 7 (W 2)).
  pose proof (spill_steps b a Image eq_refl Own56 Code56 Scratch (proj2 (owned32 x) Own32) Code32
    (pf_tag _ _ _ _ _ _ Z)) as Tail.
  pose proof (load_steps b d limit (pinBase G) 5 (fun s => s = wordState b a)
    Image (pr_index _ _ _ _ _ _ Result) Length Fit Base Read Tail) as Steps.
  assert (Run : resume 14 (fun v => v = wordState b a) u).
  { exact (resume_at_pc _ _ _ _ (pr_pc _ _ _ _ _ _ Result) Steps). }
  destruct (runs _ _ _ Run bits) as [v [rest [Exec Eq]]].
  change (v = wordState b a) in Eq. subst v.
  exists (wordState b a),rest. split; [exact Exec|]. split.
  - constructor.
    + reflexivity.
    + exact (parent_flags b G input pins origin z (subFlags (W 1) (W 1) (sub (W 1) (W 1))) Z).
    + exact (flagged_image b z tagFlags Code32).
    + exact (saved_slot a 2 (W 0) ltac:(lia) ltac:(lia) ltac:(lia) (loaded_slot d limit (pinBase G) 2 (W 0)
        (pr_handle _ _ _ _ _ _ Result))).
    + exact (saved_slot a 3 (W 2) ltac:(lia) ltac:(lia) ltac:(lia) (loaded_slot d limit (pinBase G) 3 (W 2)
        (pr_cursor _ _ _ _ _ _ Result))).
    + exact (saved_slot a 6 (W 2) ltac:(lia) ltac:(lia) ltac:(lia) (loaded_slot d limit (pinBase G) 6 (W 2)
        (pr_index _ _ _ _ _ _ Result))).
    + exact (flagged_slot z 7 (W 2) tagFlags (reader_slot_other r 4 7 (W 2) (W 2)
        ltac:(lia) ltac:(lia) ltac:(lia) (rax_slot x 7 (W 2) Scratch))).
    + exact (flagged_slot z 4 (W 2) tagFlags (name_slot_store r 4 (W 2))).
    + reflexivity.
    + exact (pr_next _ _ _ _ _ _ Result).
    + reflexivity.
    + reflexivity.
    + exact Fit.
    + exact (source_word input pins extra Match).
  - split; [reflexivity|]. intros q Off. exact (word_chain z x a q (Same32 q Off) (Same56 q Off)).
Qed.

End X64RomWordSteps.
