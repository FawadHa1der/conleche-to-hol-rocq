(** Complete original growth theorem through the actual local renaming. *)
From ConLeche Require Import AguaL AguaLMapSource AguaLMapState AguaLMapExec AguaLArenaSchema
  AguaLArenaRelation AguaLArenaGrowComplete AguaLArenaGrowOriginalModel.
Import AguaL AguaLMapSource AguaLMapState AguaLMapExec AguaLArenaSchema AguaLArenaRelation
  AguaLArenaGrowComplete AguaLArenaGrowOriginalModel.
Unset Implicit Arguments.
Module AguaLArenaGrowCompleteMap.
Theorem mapped_grow_complete p fuel f schema kind s r t : Injective f -> SchemaWF schema ->
  TierLayout schema (heap s) (locals s (f 0)) ->
  exec p fuel (mapS f (growCode (slotArray schema) kind)) s=Ok (r,t) ->
  r=Normal /\ growModel (slotArray schema) kind (locals s (f 0)) (heap s)=Some (heap t) /\
  GrowFrame (pullLocals f s) (pullLocals f t).
Proof.
  intros Inj WF Layout Run; destruct fuel as [|fuel]; [discriminate|].
  destruct (map_exec_success p (Datatypes.S fuel) f (growCode (slotArray schema) kind) s r t Inj Run)
    as [source [Source [Heap Locals]]].
  destruct (grow_original_success p fuel schema kind (pullLocals f s) r source WF Layout Source)
    as [Signal [Model Frame]].
  split; [exact Signal|]; split; [rewrite Heap; exact Model|].
  unfold GrowFrame; intros; cbn [pullLocals locals]; rewrite Locals; apply Frame; assumption.
Qed.
Print Assumptions mapped_grow_complete.
End AguaLArenaGrowCompleteMap.
