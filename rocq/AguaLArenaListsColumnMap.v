(** Injective source renaming of the actual inline reader, with exact
    output and a proved footprint for every untouched local. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import X64Words AguaL AguaLBce AguaLBceFacts AguaLBcePostContract AguaLBcePost
  AguaLMapSource AguaLMapState AguaLMapExec AguaLArenaGrowSourceFrame
  AguaLArenaLevelColumnCode AguaLArenaListsColumnRead AguaLArenaListsColumnCode.
Import ListNotations X64Words AguaL AguaLBce AguaLBceFacts AguaLBcePostContract AguaLBcePost
  AguaLMapSource AguaLMapState AguaLMapExec AguaLArenaGrowSourceFrame
  AguaLArenaLevelColumnCode AguaLArenaListsColumnRead AguaLArenaListsColumnCode.
Unset Implicit Arguments.
Module AguaLArenaListsColumnMap.
Theorem lists_column_writes table j : In j (writes (listsColumnRead table)) ->
  j=5%nat \/ j=6%nat \/ j=7%nat \/ j=8%nat.
Proof.
  cbn [listsColumnRead levelColumnHead listsColumnTail levelColumnBranch writes app In]; intuition congruence.
Qed.
Theorem mapped_lists_column_read p fuel f table s r final : Injective f ->
  step p (exec p fuel) (mapS f (listsColumnRead table)) s=Ok (r,final) ->
  r=Normal /\ heap final=heap s /\
  locals final (f 5%nat)=listsHasParam table (heap s) (locals s (f 1%nat)) /\
  (forall j,j<>f 5%nat -> j<>f 6%nat -> j<>f 7%nat -> j<>f 8%nat -> locals final j=locals s j).
Proof.
  intros Inj Run.
  assert (Execution:exec p (Datatypes.S fuel) (mapS f (listsColumnRead table)) s=Ok (r,final)) by exact Run.
  destruct (map_exec_success p (Datatypes.S fuel) f (listsColumnRead table) s r final Inj Execution)
    as [source [Read [Heap Locals]]].
  destruct (lists_column_read p (exec p fuel) table (pullLocals f s) r source Read) as [Signal [Memory [Value Frame]]].
  split; [exact Signal|split; [rewrite Heap; exact Memory|split; [rewrite Locals; exact Value|]]].
  intros j J5 J6 J7 J8; apply (post_locals (@fsound_stepExec p fuel _ _ empty _ _ Run (holds_empty s))).
  rewrite writes_renamed; intro Member; apply in_map_iff in Member as [x [Same Written]].
  destruct (lists_column_writes table x Written) as [E|[E|[E|E]]]; subst x; congruence.
Qed.
Print Assumptions mapped_lists_column_read.
End AguaLArenaListsColumnMap.
