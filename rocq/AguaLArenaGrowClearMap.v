(** Transfer the complete clearing prefix through the original injective
    growth-variable renaming, retaining its actual caller locals. *)
From ConLeche Require Import AguaL AguaLMapSource AguaLMapState AguaLMapExec
  AguaLArenaSchema AguaLArenaRelation AguaLArenaGrowClear.
Import AguaL AguaLMapSource AguaLMapState AguaLMapExec AguaLArenaSchema
  AguaLArenaRelation AguaLArenaGrowClear.
Unset Implicit Arguments.
Module AguaLArenaGrowClearMap.
Theorem clear_post_renamed f schema s source target : Renamed f source target ->
  ClearPost schema (pullLocals f s) source ->
  ClearPost schema (pullLocals f s) (pullLocals f target).
Proof.
  intros [Heap Locals] [Tier [Count [Cursor Effect]]]; unfold ClearPost;
    cbn [pullLocals heap locals]; rewrite Heap,!Locals.
  split; [exact Tier|]; split; [exact Count|]; split; assumption.
Qed.
Theorem mapped_grow_clear p fuel f schema s r t : Injective f ->
  TierLayout schema (heap s) (locals s (f 0)) ->
  exec p fuel (mapS f (growClear (slotArray schema))) s=Ok (r,t) ->
  r=Normal /\ ClearPost schema (pullLocals f s) (pullLocals f t).
Proof.
  intros Inj Layout Run.
  destruct (map_exec_success p fuel f (growClear (slotArray schema)) s r t Inj Run)
    as [final [Source Frame]].
  destruct (grow_clear_success p fuel schema (pullLocals f s) r final Layout Source) as [Signal Post].
  split; [exact Signal|]; eapply clear_post_renamed; eassumption.
Qed.
Print Assumptions mapped_grow_clear.
End AguaLArenaGrowClearMap.
