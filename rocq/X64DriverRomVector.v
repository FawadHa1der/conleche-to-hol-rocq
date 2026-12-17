(** Preserve the existing execution through the interner. On successful
    return, the next eight ticks reach the first vector write. The next
    seven or nine ticks use the same remaining stream. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith.
From ConLeche Require Import X64Words X64 X64SetupStoreBytes X64TextImage
  X64AbiMemRelHidden X64InternalImage X64ExecutionBound X64NumericExecution X64MainMoves
  X64DriverNanonMiss X64DriverRomChild X64DriverRomBlock X64DriverRomStringCall
  X64DriverRomStringExit X64InternalNstr X64RomStringCallBytes X64DriverRomStringReturn
  X64NstrPush X64NstrGuard X64RomEqRun X64DriverRomEq X64DriverRomEqSlots
  X64RomVectorMemory X64RomVectorStore X64RomVectorTail X64RomVectorSource
  AguaLAbiLayout AguaLCheckerImage AguaLPhysicalLayout AguaLStatementPost AguaCheckerTable.
Import X64Words X64 X64SetupStoreBytes X64TextImage X64AbiMemRelHidden X64InternalImage
  X64ExecutionBound X64NumericExecution X64MainMoves X64DriverNanonMiss X64DriverRomChild
  X64DriverRomBlock X64DriverRomStringCall X64DriverRomStringExit X64InternalNstr
  X64RomStringCallBytes X64DriverRomStringReturn X64NstrPush X64NstrGuard X64RomEqRun
  X64DriverRomEq X64DriverRomEqSlots X64RomVectorMemory X64RomVectorStore
  X64RomVectorTail X64RomVectorSource AguaLAbiLayout AguaLCheckerImage
  AguaLPhysicalLayout AguaLStatementPost.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64DriverRomVector.
Local Opaque checkerTable checkerText nstrPushed.

Definition VectorTrace b G input pins y :=
  forall bits, exists w r t v mid next n final rest,
    NumericStringCall b G input pins w r t y bits v mid /\
    drive numericExecute 5 v mid = Some (afterGuard b G v,next) /\
    drive numericExecute 245 y bits = Some (afterGuard b G v,next) /\
    GuardResult b G input pins v (afterGuard b G v) /\
    drive numericExecute n (afterGuard b G v) next = Some (final,rest) /\
    drive numericExecute (245 + n) y bits = Some (final,rest) /\
    NstrExit b G input pins v final /\ NstrResult b G input pins v final /\
    ((GPost G (frameTop (machine v) 0) (machine v) (machine final) /\
      pc final = W (b + 1763538)) \/
     (pc final = returnPC b /\
      exists out remaining s more ticks z last,
        drive numericExecute 11 final rest = Some (out,remaining) /\
        drive numericExecute (245 + n + 11) y bits = Some (out,remaining) /\
        RomEqResult b G (nstrPushed input pins) v out /\
        drive numericExecute 8 out remaining = Some (s,more) /\
        drive numericExecute (245 + n + 11 + 8) y bits = Some (s,more) /\
        Stored b G (nstrPushed input pins) (machine out) s /\
        drive numericExecute ticks s more = Some (z,last) /\
        drive numericExecute (8 + ticks) out remaining = Some (z,last) /\
        drive numericExecute (245 + n + 11 + 8 + ticks) y bits = Some (z,last) /\
        TailResult b G (nstrPushed input pins) (machine out) ticks z /\
        VectorSource (nstrPushed input pins) out z)).

Lemma vector_trace b G input pins y :
  LayoutOk G -> layoutTable G = checkerTable -> LayoutApart (checkerImage b) G ->
  0 <= b -> 2633170 + b < wordModulus ->
  EqSlotsTrace b G input pins y -> VectorTrace b G input pins y.
Proof.
  intros Layout Table Apart Low High [Run Slots] bits.
  destruct (Run bits) as [w [r [t [v [mid [next [n [final [rest
    [Call [Head [Prefix [Guard [Suffix [Whole [Exit [Result Cases]]]]]]]]]]]]]]]]].
  exists w,r,t,v,mid,next,n,final,rest.
  split; [exact Call|]. split; [exact Head|]. split; [exact Prefix|].
  split; [exact Guard|]. split; [exact Suffix|]. split; [exact Whole|].
  split; [exact Exit|]. split; [exact Result|].
  destruct Cases as [Exhausted|[PC [out [remaining [Return [Prior Eq]]]]]].
  - left. exact Exhausted.
  - right. split; [exact PC|].
    pose proof (Slots w r t bits v mid _ out Call Eq) as Saved.
    destruct (first_store b G (nstrPushed input pins) v out Layout Table Apart Low High
      (first_room input pins) Eq Saved remaining) as [s [more [Write Store]]].
    destruct (next_or_exhausted b G (nstrPushed input pins) (machine out) s
      Layout Low High Store more) as [ticks [z [last [Jump Tail]]]].
    pose proof (drive_more numericExecute (245+n+11)%nat 8 y bits out remaining
      s more Prior Write) as ToWrite.
    exists out,remaining,s,more,ticks,z,last.
    split; [exact Return|]. split; [exact Prior|]. split; [exact Eq|].
    split; [exact Write|]. split; [exact ToWrite|]. split; [exact Store|].
    split; [exact Jump|]. split.
    + exact (drive_more numericExecute 8 ticks out remaining s more z last Write Jump).
    + split.
      * exact (drive_more numericExecute (245+n+11+8)%nat ticks y bits s more z last ToWrite Jump).
      * split; [exact Tail|]. exact (vector_source b G _ v out s ticks z Eq Store Tail).
Qed.

Theorem mapped_vector_store b d target base size ip pp sp input pins extra :
  ReaderInputs b d target base size ip pp sp input pins extra ->
  0 <= b -> 2633170 + b < wordModulus ->
  BytesAt (dmem d) (W (1500476+b)) checkerText ->
  TextApart (1500476+b) (List.length checkerText)
    base size ip (List.length input) pp (List.length pins) sp ->
  let G := abiLayout checkerTable base ip (List.length input) pp (List.length pins) in
  ThroughMiss b d G base size sp input pins (VectorTrace b G input pins).
Proof.
  intros Inputs Low High Bytes Separate G.
  pose proof (mapped_eq_slots b d target base size ip pp sp input pins extra
    Inputs Low High Bytes Separate) as Before.
  pose proof (reader_context Inputs) as Ctx.
  pose proof (reader_image_apart b d target base size ip pp sp input pins extra
    Inputs (text_apart _ _ _ _ _ _ _ _ _ Separate)) as Safe.
  eapply (map_miss b d G base size sp input pins); [|exact Before].
  intros w r t x y _ _ _ _ _ Previous.
  exact (vector_trace b G input pins y (ctx_layout _ _ _ _ _ _ _ _ _ Ctx)
    (ctx_table _ _ _ _ _ _ _ _ _ Ctx) Safe Low High Previous).
Qed.

End X64DriverRomVector.
Print Assumptions X64DriverRomVector.vector_trace X64DriverRomVector.mapped_vector_store.
