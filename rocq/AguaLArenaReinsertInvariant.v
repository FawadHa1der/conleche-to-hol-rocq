(** The pinned reinsertion invariant: every slot is free, live, or marked
    in a remaining range; every node is marked or reachable from its home. *)
From Stdlib Require Import ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaSlots AguaLArenaGrowthFrame
  AguaLArenaGrowthValues AguaLArenaGrowUpModel AguaLArenaGrowSweepModel.
Import X64Words AguaL AguaLArenaMemory AguaLArenaSlots AguaLArenaGrowthFrame AguaLArenaGrowthValues
  AguaLArenaGrowUpModel AguaLArenaGrowSweepModel.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaReinsertInvariant.
Definition RawSlotOK a ob upper bt c (KP:word->word->Prop) (later:word->Prop) m i j :=
  let v:=upRead m a ob j in let q:=sweepKey a ob j m in
  U v<=U bt \/
  (LiveU bt v /\ U v<=U bt+U c /\ KP (sub (sub v bt) (W 1)) q) \/
  (halfModulus<=U v /\ U bt<U (sub v markWord) /\ U (sub v markWord)<=U bt+U c /\
   KP (sub (sub (sub v markWord) bt) (W 1)) q /\ ((U i<=U j /\ U j<U upper) \/ later j)).
Definition FoundU a ob n bt (hs:word->word) m x := exists d,
  upRead m a ob (walk n (home (hs x) n) d)=nodeWord bt x /\
  forall e,(e<d)%nat -> LiveU bt (upRead m a ob (walk n (home (hs x) n) e)).
Record ReinsInv a ob n upper bt c KP hs later m0 m i : Prop := {
  reins_frame : GrowthFrame a m0 m;
  reins_header0 : readWord m a (W 0)=readWord m0 a (W 0);
  reins_header1 : readWord m a (W 1)=readWord m0 a (W 1);
  reins_slots : forall j,U j<U n -> RawSlotOK a ob upper bt c KP later m i j;
  reins_nodes : forall x,U x<U c ->
    (exists j,U j<U n /\ upRead m a ob j=add (nodeWord bt x) markWord) \/ FoundU a ob n bt hs m x
}.
Theorem reins_weaken a ob n upper bt c KP hs later m0 m i upper' later' i' :
  ReinsInv a ob n upper bt c KP hs later m0 m i ->
  (forall j,((U i<=U j /\ U j<U upper) \/ later j) -> ((U i'<=U j /\ U j<U upper') \/ later' j)) ->
  ReinsInv a ob n upper' bt c KP hs later' m0 m i'.
Proof.
  intros [Frame H0 H1 Slots Nodes] Range; constructor; try assumption.
  intros j Index; specialize (Slots j Index); unfold RawSlotOK in *.
  destruct Slots as [Free|[Live|[Marked [Value [Bound [Key Location]]]]]]; [left; exact Free|right; left; exact Live|].
  right; right; repeat split; try assumption; apply Range; exact Location.
Qed.
Theorem reins_marked_slot a ob upper bt c KP later m i j : U bt<halfModulus ->
  RawSlotOK a ob upper bt c KP later m i j -> halfModulus<=U (upRead m a ob j) ->
  U bt<U (sub (upRead m a ob j) markWord) /\ U (sub (upRead m a ob j) markWord)<=U bt+U c /\
  KP (sub (sub (sub (upRead m a ob j) markWord) bt) (W 1)) (sweepKey a ob j m) /\
  ((U i<=U j /\ U j<U upper) \/ later j).
Proof.
  intros Base Slot Marked; destruct Slot as [Free|[[[Above Below] Other]|[M Rest]]]; [lia|lia|exact Rest].
Qed.
Theorem reins_no_marked a ob n upper bt c KP hs m0 m i : U bt<halfModulus -> U upper<=U i ->
  ReinsInv a ob n upper bt c KP hs (fun _=>False) m0 m i ->
  forall j,U j<U n -> U (upRead m a ob j)<halfModulus.
Proof.
  intros Base End Inv j Index; destruct (reins_slots a ob n upper bt c KP hs (fun _=>False) m0 m i Inv j Index)
    as [Free|[[[Above Below] Other]|[Marked [Value [Bound [Key [[Lo Hi]|Impossible]]]]]]]; lia || contradiction.
Qed.
Theorem reins_all_found a ob n upper bt c KP hs m0 m i : U bt+U c+1<halfModulus -> U upper<=U i ->
  ReinsInv a ob n upper bt c KP hs (fun _=>False) m0 m i ->
  forall x,U x<U c -> FoundU a ob n bt hs m x.
Proof.
  intros Bound End Inv x Index; destruct (reins_nodes a ob n upper bt c KP hs (fun _=>False) m0 m i Inv x Index)
    as [[j [Inside Marked]]|Found]; [|exact Found].
  assert (Base:U bt<halfModulus) by (pose proof (U_range c); lia).
  pose proof (reins_no_marked a ob n upper bt c KP hs m0 m i Base End Inv j Inside) as Free.
  rewrite Marked in Free; pose proof (node_word_marked bt c x Bound Index); lia.
Qed.
Print Assumptions reins_all_found.
End AguaLArenaReinsertInvariant.
