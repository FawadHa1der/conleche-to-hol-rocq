(** The same recursive compiler run handles any traversal count that fits
    in a word. Its source interpretation is the actual walkNames recursion,
    with one counted event per completed name. Errors and machine exhaustion
    remain distinct, and the caller stack post is retained on every exit. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64CodeOverlay X64ExecutionBound
  X64NumericExecution X64AbiMemRelHidden X64InternalExit X64InternalImage
  X64CheckerInternal X64CheckerLoopCall X64InternEntryBytes X64RomNamesHead
  AguaL AguaLCompileContext AguaLFunctionAllocation AguaLWFCalleeEntry
  AguaLNoCallFunctionComplete AguaLPhysicalLayout AguaLPhysicalMemory AguaLPhysicalReturn
  AguaLStatementPost AguaLStatementContract AguaLInlineRun AguaLCheckLoadedNames
  AguaLRomNameHistory AguaCheckerTable AguaCheckerSourceProgram
  AguaCheckerInlinedProgram AguaCheckerInlineProgram AguaCheckerInlinedPart045.
Import ListNotations X64Words X64 X64CodeOverlay X64ExecutionBound
  X64NumericExecution X64AbiMemRelHidden X64InternalExit X64InternalImage
  X64CheckerInternal X64CheckerLoopCall X64InternEntryBytes X64RomNamesHead
  AguaLCompileContext AguaLFunctionAllocation AguaLWFCalleeEntry
  AguaLNoCallFunctionComplete AguaLPhysicalLayout AguaLPhysicalMemory AguaLPhysicalReturn
  AguaLStatementPost AguaLStatementContract AguaLInlineRun AguaLCheckLoadedNames
  AguaLRomNameHistory.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64RomNamesLoop.

Lemma names_label b : checkerLabel b (functionLabel "rom_names_to") = romNamesPC b.
Proof.
  refine (indexed_pc "ca_f_rom_names_to" 936952 b _ _).
  - vm_compute. reflexivity.
  - intro Eq. apply (f_equal U) in Eq. rewrite !U_W in Eq. discriminate.
Qed.

Definition traversalArgs a n i := [a; address n; address i].
Lemma names_frame : functionFrame AguaCheckerInlinedFn1457 = 5%nat.
Proof. vm_compute. reflexivity. Qed.

Lemma traversal_incoming d a n i :
  regs d RDI = a -> regs d R8 = address n -> regs d R9 = address i ->
  IncomingABI AguaCheckerInlinedFn1457 (traversalArgs a n i) d.
Proof.
  intros Start Count Index. constructor.
  - change (forall j r, nth_error [RDI; R8; R9] j = Some r ->
      regs d r = nth j (traversalArgs a n i) (W 0)).
    intros [|[|[|[|j]]]] r Hit; cbn [nth_error] in Hit; try discriminate;
      injection Hit as Eq; subst r.
    + exact Start.
    + exact Count.
    + exact Index.
  - intro Longer. change (6 < 3)%nat in Longer. lia.
Qed.

Local Opaque checkerTable AguaCheckerSourceProgram AguaCheckerInlinedProgram.
Definition namesContext G := checkerContext G "rom_names_to" AguaCheckerInlinedFn1457.
Lemma traversal_space G d :
  Z.of_nat (stackLow G) + 48 <= U (regs d RSP) ->
  UncheckedSpace G (namesContext G) checkerStacks "rom_names_to" AguaCheckerInlinedFn1457 d.
Proof.
  intros Room _ _. rewrite names_frame.
  change (40 <= U (regs d RSP) - Z.of_nat (stackLow G)). lia.
Qed.

Definition NamesOutcome b G d ret (source : AguaL.result (list word * AguaL.mem))
    (r : AguaL.result (word * AguaL.mem)) final :=
  let u := machine final in
  (pc final = ret /\ TPost G 0 d u /\
    exists c h, r = AguaL.Ok (c,h) /\ source = AguaL.Ok ([c],h) /\
      MemRel G h (dmem u) /\ regs u RAX = c) \/
  (GPost G (frameTop d 0) d u /\
    ((pc final = W (b + 1763547) /\
      exists e, r = AguaL.Error e /\ source = AguaL.Error e /\ PlainError e) \/
     (pc final = W (b + 1763554) /\ r = AguaL.Error (AguaL.Aborted (regs u RBX)) /\
       source = AguaL.Error (AguaL.Aborted (regs u RBX))) \/
     pc final = W (b + 1763538))).

Lemma cursor_output G c d :
  ResultOut (namesContext G) [c] d -> regs d RAX = c.
Proof. intros [Count Out]. exact (Out O Count). Qed.

Lemma classify_names b G d ret source r final :
  RunRef source (singleton r) ->
  InternalExit G (namesContext G) d ret
    (W (b + 1763547)) (W (b + 1763554)) (W (b + 1763538)) (singleton r) final ->
  NamesOutcome b G d ret source r final.
Proof.
  intros Ref [[PC [Post [vs [m [Value [Mem Out]]]]]]|[Post Branch]].
  - left. split; [exact PC|]. split; [exact Post|].
    destruct r as [[c h]|err]; cbn [singleton] in Value; [|discriminate].
    injection Value as V M. subst vs m.
    exists c,h. exact (conj eq_refl (conj Ref (conj Mem (cursor_output G c _ Out)))).
  - right. split; [exact Post|].
    destruct Branch as [[PC [e [Value Plain]]]|[[PC Value]|PC]].
    + left. split; [exact PC|]. exists e.
      destruct r as [[c h]|err]; cbn [singleton] in Value; [discriminate|].
      injection Value as E. subst err. split; [reflexivity|]. split; [|exact Plain].
      destruct e; [exact (False_rect _ (proj1 Plain eq_refl))|exact Ref|exact Ref|exact Ref].
    + right. left. split; [exact PC|].
      destruct r as [[c h]|err]; cbn [singleton] in Value; [discriminate|].
      injection Value as E. subst err. exact (conj eq_refl Ref).
    + right. right. exact PC.
Qed.

Definition originalNames fuel a n i m :=
  AguaL.run AguaCheckerSourceProgram (Datatypes.S fuel) "rom_names_to" (traversalArgs a n i) m.
Definition loopRun fuel a n i m := walkNames fuel a (address n) (address i) m.

Record NamesExit b G fuel a n i m d ret final : Prop := {
  nx_image : LoadedImage (checkerImage b) (dmem (machine final));
  nx_compiler : CheckerExit b G "rom_names_to" AguaCheckerInlinedFn1457
    d ret fuel (traversalArgs a n i) m final;
  nx_history : Accounted fuel n i a m (loopRun fuel a n i m);
  nx_result : NamesOutcome b G d ret (originalNames fuel a n i m) (loopRun fuel a n i m) final
}.

Lemma traversal_exit b G fuel a n i m d ret final :
  Z.of_nat n < wordModulus ->
  InlinedExit b G "rom_names_to" AguaCheckerInlinedFn1457 d ret fuel (traversalArgs a n i) m final ->
  CheckerExit b G "rom_names_to" AguaCheckerInlinedFn1457 d ret fuel (traversalArgs a n i) m final ->
  NamesExit b G fuel a n i m d ret final.
Proof.
  intros Fits Inline Source. constructor.
  - exact (proj1 Source).
  - exact Source.
  - exact (account_walk fuel n i a m Fits).
  - pose proof (checker_inlined_run_ref fuel "rom_names_to" (traversalArgs a n i) m) as Ref.
    unfold InlinedExit, traversalArgs in Inline. unfold traversalArgs in Ref.
    rewrite run_names in Ref, Inline.
    exact (classify_names b G d ret (originalNames fuel a n i m) (loopRun fuel a n i m)
      final Ref Inline).
Qed.

Theorem run_names_loop b G fuel a n i m s ret :
  0 <= b -> 2633170 + b < wordModulus ->
  LayoutOk G -> layoutTable G = checkerTable ->
  LoadedImage (checkerImage b) (dmem (machine s)) -> LayoutApart (checkerImage b) G ->
  Z.of_nat n < wordModulus -> U (regs (machine s) R14) < Z.of_nat fuel ->
  RomNamesEntry b G m a (address n) (address i) ret s ->
  exists bound, forall bits, exists steps final rest,
    (steps <= bound)%nat /\
    drive numericExecute steps s bits = Some (final,rest) /\
    NamesExit b G fuel a n i m (machine s) ret final.
Proof.
  intros Low High Layout Table Loaded Apart Fits Fuel Entry.
  destruct Entry as [PC Memory Bounds Space Base Return Start Count Index _].
  destruct (checker_loop_call b G "rom_names_to" AguaCheckerInlinedFn1457
    (machine s) ret fuel (traversalArgs a n i) m Low High Layout Table traversal_lookup
    Loaded Apart Memory Base Bounds eq_refl ltac:(change (3 <= 6)%nat; lia)
    (traversal_incoming (machine s) a n i Start Count Index)
    (traversal_space G (machine s) Space) Fuel Return) as [bound Run].
  rewrite names_label, <- PC in Run.
  exists bound. intro bits.
  destruct (Run bits) as [steps [final [rest [Limit [Drive [Inline Source]]]]]].
  exists steps,final,rest. split; [exact Limit|]. split.
  - destruct s. exact Drive.
  - exact (traversal_exit b G fuel a n i m (machine s) ret final Fits Inline Source).
Qed.

End X64RomNamesLoop.
Print Assumptions X64RomNamesLoop.names_label X64RomNamesLoop.classify_names
  X64RomNamesLoop.run_names_loop.
