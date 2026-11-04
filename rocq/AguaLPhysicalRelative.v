(** No undeclared-array premise is added to Layout.Ok. The world is ghost
    data: undeclared bases may be chosen table-relative, while every declared
    base is fixed by the actual layout and its conditional tbl64 law. *)
From Stdlib Require Import Bool.Bool Arith.PeanoNat ZArith.ZArith.
From ConLeche Require Import X64Words X64 AguaL AguaLHeapView AguaLTable AguaLWFPool
  AguaLPhysicalLayout AguaLPhysicalMemory AguaLPhysicalTableState.
Import X64Words X64 AguaLHeapView AguaLTable AguaLWFPool AguaLPhysicalLayout AguaLPhysicalMemory AguaLPhysicalTableState.
Set Implicit Arguments.
Module AguaLPhysicalRelative.
Lemma layout_relative_base G a off : LayoutOk G -> tbl64 (layoutTable G) a=Some off ->
  wordBase (layoutWorld G) a=tableCell G (Z.of_nat off).
Proof.
  intros L Entry; cbn [layoutWorld wordBase]; destruct (dom64 (layoutTable G) a) eqn:Dom.
  - rewrite (@layout_relative G L a off Dom Entry); unfold address,tableCell; rewrite Nat2Z.inj_add; reflexivity.
  - now rewrite Entry.
Qed.
Theorem physical_relative_table G d : LayoutOk G -> U (regs d R15)=Z.of_nat (tableAddress G) ->
  RelativeTable (layoutTable G) (layoutWorld G) d.
Proof.
  intros L R; unfold RelativeTable; destruct (tbl (layoutTable G)) as [[a off]|] eqn:Entry; [|exact I].
  rewrite (@descriptor_table_cell G d) by exact R; apply layout_relative_base; [exact L|].
  unfold tbl64; rewrite Entry; cbn [AguaL.hi AguaL.arr AguaL.tier0 negb andb]; rewrite Nat.eqb_refl; reflexivity.
Qed.
Print Assumptions physical_relative_table.
End AguaLPhysicalRelative.
