(** The source meaning of the sequential driver's marker protocol.
    Phase A supplies either its own result or the exact heap/range passed
    to phase B. Resource exits are handled by ProgramOutcome, not hidden
    in this deterministic source computation. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words X64 AguaL AguaLTable AguaLPhysicalLayout AguaLPhysicalMemory
  AguaLCompilerOutcome AguaLDriverSuccess.
Import ListNotations X64Words X64 AguaLTable AguaLPhysicalLayout AguaLPhysicalMemory
  AguaLCompilerOutcome AguaLDriverSuccess.
Unset Implicit Arguments.
Module AguaLDriverSource.
Definition DriverResult (first:AguaL.result (list word*AguaL.mem))
    (second:word->AguaL.mem->AguaL.result (list word*AguaL.mem)) :=
  match first with
  | AguaL.Ok (vs,m)=>if Z.ltb (U (hd (W 0) vs)) halfModulus then first
      else second (sub (hd (W 0) vs) (W halfModulus)) m
  | AguaL.Error _=>first end.
Definition DriverLayout (a b:physicalLayout) (first:AguaL.result (list word*AguaL.mem)) :=
  match first with
  | AguaL.Ok (vs,_)=>if Z.ltb (U (hd (W 0) vs)) halfModulus then a else b
  | AguaL.Error _=>a end.
Lemma driver_layout_cases a b first (P:physicalLayout->Prop) : P a -> P b -> P (DriverLayout a b first).
Proof. intros A B; destruct first as [[vs m]|e]; cbn [DriverLayout]; [destruct (Z.ltb (U (hd (W 0) vs)) halfModulus)|]; assumption. Qed.
Theorem driver_failure_outcome a b first second d : ProgramOutcome a first d -> regs d RDX<>W 0 ->
  ProgramOutcome (DriverLayout a b first) (DriverResult first second) d.
Proof.
  intros [Resource|Outcome] Failed; [left; exact Resource|].
  destruct first as [[vs m]|e]; [destruct Outcome as [Zero _]; contradiction|].
  exact (or_intror Outcome).
Qed.
Theorem driver_unmarked_source a b first second d : (0<nres (layoutTable a))%nat ->
  ProgramOutcome a first d -> regs d RDX=W 0 -> (U (regs d RAX)<halfModulus)%Z ->
  DriverLayout a b first=a /\ DriverResult first second=first.
Proof.
  intros Results Outcome Status Small.
  destruct (driver_successful_word a first d Results Outcome Status) as [vs [m [Run [Value Memory]]]].
  subst first; unfold DriverLayout,DriverResult; rewrite <-Value,(proj2 (Z.ltb_lt _ _) Small); split; reflexivity.
Qed.
Theorem driver_marked_source a b first second d : (0<nres (layoutTable a))%nat ->
  ProgramOutcome a first d -> regs d RDX=W 0 -> (halfModulus<=U (regs d RAX))%Z ->
  exists vs m,first=AguaL.Ok (vs,m) /\ MemRel a m (dmem d) /\
    DriverLayout a b first=b /\ DriverResult first second=second (sub (regs d RAX) (W halfModulus)) m.
Proof.
  intros Results Outcome Status Marked.
  destruct (driver_successful_word a first d Results Outcome Status) as [vs [m [Run [Value Memory]]]].
  exists vs,m; split; [exact Run|split; [exact Memory|]].
  subst first; unfold DriverLayout,DriverResult; rewrite <-Value,(proj2 (Z.ltb_ge _ _) Marked); split; reflexivity.
Qed.
Print Assumptions driver_marked_source.
End AguaLDriverSource.
