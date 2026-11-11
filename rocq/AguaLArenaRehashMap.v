(** Transfer both actual marked-range loops through the original injective
    constructor-local renaming, preserving the full memory outcome. *)
From Stdlib Require Import ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLMapSource AguaLMapState AguaLMapExec
  AguaLArenaRehashCode AguaLArenaRehashStep AguaLArenaRehashLoop AguaLArenaRehashRanges.
Import X64Words AguaL AguaLMapSource AguaLMapState AguaLMapExec AguaLArenaRehashCode
  AguaLArenaRehashStep AguaLArenaRehashLoop AguaLArenaRehashRanges.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaRehashMap.
Theorem mapped_rehash_success p fuel f sa kind upper s r t : Injective f -> RangeEnd upper ->
  exec p fuel (mapS f (rehashLoop sa kind upper)) s=Ok (r,t) ->
  r=Normal /\ rehashAt sa kind upper (pullLocals f s)=Some (heap t,locals t (f 8%nat)) /\
  U (locals t (f upper))<=U (locals t (f 3%nat)) /\ RehashFrame (pullLocals f s) (pullLocals f t).
Proof.
  intros Inj End Run.
  destruct (map_exec_success p fuel f (rehashLoop sa kind upper) s r t Inj Run) as [source [Source [Heap Locals]]].
  destruct (rehash_loop_success p fuel sa kind upper (pullLocals f s) r source End Source)
    as [Signal [Model [Done Frame]]].
  split; [exact Signal|]; split; [rewrite Heap,Locals; exact Model|]; split.
  - rewrite !Locals; exact Done.
  - unfold RehashFrame; intros; cbn [pullLocals locals]; rewrite Locals; apply Frame; assumption.
Qed.
Theorem mapped_ranges_success p fuel f sa kind s r t : Injective f ->
  exec p fuel (mapS f (rangesCode sa kind)) s=Ok (r,t) ->
  r=Normal /\ rangesAt sa kind (pullLocals f s)=Some (heap t) /\
  RehashFrame (pullLocals f s) (pullLocals f t).
Proof.
  intros Inj Run; destruct fuel as [|fuel]; [discriminate|].
  destruct (map_exec_success p (Datatypes.S fuel) f (rangesCode sa kind) s r t Inj Run)
    as [source [Source [Heap Locals]]].
  destruct (ranges_code_success p fuel sa kind (pullLocals f s) r source Source) as [Signal [Model Frame]].
  split; [exact Signal|]; split; [rewrite Heap; exact Model|].
  unfold RehashFrame; intros; cbn [pullLocals locals]; rewrite Locals; apply Frame; assumption.
Qed.
Print Assumptions mapped_ranges_success.
End AguaLArenaRehashMap.
