(** A finite check discharges the compiler's initial minimum-table fact
    from physical LayoutOk/MemRel. It checks declared word-array keys and
    first-match lookup, so duplicate or out-of-domain hints are explicit. *)
From Stdlib Require Import Lists.List Bool.Bool NArith.NArith Arith.PeanoNat.
From ConLeche Require Import AguaL AguaLFunctionTrees AguaLTable AguaLInitialFlow AguaLPhysicalLayout AguaLPhysicalMemory.
Import AguaLFunctionTrees AguaLTable AguaLInitialFlow AguaLPhysicalLayout AguaLPhysicalMemory.
Set Implicit Arguments.
Module AguaLMinimumTableCheck.
Definition minimumEntryCheck t entry :=
  (match treeFind (fst entry) (lmap t) with Some pos=>Nat.leb (nb t) pos|None=>false end) &&
  Nat.leb (snd entry) (lookupMinimum (fst entry) (mins t)).
Definition minimumTableCheck t := forallb (minimumEntryCheck t) (mins t).
Theorem minimum_table_check_sound G m d locals : minimumTableCheck (layoutTable G)=true ->
  LayoutOk G -> MemRel G m d -> MinimumTable (layoutTable G) (AguaL.State m locals).
Proof.
  intros Checked L Memory a n Member; unfold minimumTableCheck in Checked; apply forallb_forall with (x:=(arrayCode a,n)) in Checked; [|exact Member].
  unfold minimumEntryCheck in Checked; cbn [fst snd] in Checked; apply andb_true_iff in Checked; destruct Checked as [Domain Bound].
  change (dom64 (layoutTable G) a=true) in Domain; apply Nat.leb_le in Bound.
  change (n<=List.length (AguaL.words m a))%nat; rewrite (mem_size64 Memory a Domain).
  apply Nat.le_trans with (m:=min64 (layoutTable G) a); [exact Bound|apply (layout_minimum L),Domain].
Qed.
Print Assumptions minimum_table_check_sound.
End AguaLMinimumTableCheck.
