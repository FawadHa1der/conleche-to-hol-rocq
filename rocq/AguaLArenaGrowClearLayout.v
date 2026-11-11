(** The original clear prefix establishes the doubled physical TierLayout;
    no extra allocation/room premise is added to the successful source run. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLBceState AguaLArenaSchema AguaLArenaSlots
  AguaLArenaRelation AguaLArenaGrowHeadCode AguaLArenaGrowHeadState AguaLArenaGrowHeadBounds
  AguaLArenaGrowArithmetic AguaLArenaGrowClear AguaLArenaGrowClearReads.
Import ListNotations X64Words AguaL AguaLBceState AguaLArenaSchema AguaLArenaSlots
  AguaLArenaRelation AguaLArenaGrowHeadCode AguaLArenaGrowHeadState AguaLArenaGrowHeadBounds
  AguaLArenaGrowArithmetic AguaLArenaGrowClear AguaLArenaGrowClearReads.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaGrowClearLayout.
Local Opaque U W add mul sub.
Theorem grow_clear_room p fuel schema s r t : TierLayout schema (heap s) (locals s 0) ->
  exec p fuel (growClear (slotArray schema)) s=Ok (r,t) ->
  U (slotOffset (slotArray schema) (heap s) (locals s 0))+2+
    4*U (slotCount (slotArray schema) (heap s) (locals s 0))<=
    Z.of_nat (List.length (words (heap s) (tierA (slotArray schema) (locals s 0)))).
Proof.
  intros Layout Run; destruct fuel as [|fuel]; [discriminate|].
  change (step p (exec p fuel) (growClear (slotArray schema)) s=Ok (r,t)) in Run; cbn [growClear step] in Run.
  destruct (step p (exec p fuel) (growHead (slotArray schema)) s) as [[signal mid]|err] eqn:Head;
    cbn [bind] in Run; [|discriminate].
  destruct (grow_head_bounds p (exec p fuel) schema s signal mid Layout Head)
    as [Signal [State [Tier [Cursor [Count [Wrap Room]]]]]].
  rewrite Tier,Cursor,Count,State,grow_head_memory,size_set64 in Room; lia.
Qed.
Theorem grow_clear_layout p fuel schema s r t : TierLayout schema (heap s) (locals s 0) ->
  exec p fuel (growClear (slotArray schema)) s=Ok (r,t) ->
  r=Normal /\ ClearPost schema s t /\ TierLayout schema (heap t) (locals t 0).
Proof.
  intros Layout Run.
  destruct (grow_clear_success p fuel schema s r t Layout Run) as [Signal Post].
  pose proof (grow_clear_room p fuel schema s r t Layout Run) as Room.
  destruct (clear_header schema s t Layout Post) as [Count Offset].
  pose proof Post as Keep; destruct Post as [Tier Rest]; split; [exact Signal|]; split; [exact Keep|].
  rewrite Tier; destruct Layout as [Len [Positive [Multiple [OldRoom Persistent]]]].
  destruct (grow_arithmetic (slotCount (slotArray schema) (heap s) (locals s 0))
    (slotOffset (slotArray schema) (heap s) (locals s 0))
    (Z.of_nat (List.length (words (heap s) (tierA (slotArray schema) (locals s 0)))))
    Len Positive Multiple OldRoom) as [Double Remaining].
  unfold TierLayout; rewrite (clear_sizes schema s t (tierA (slotArray schema) (locals s 0)) Keep),Count,Offset,Double.
  split; [exact Len|]; split; [lia|]; split.
  - rewrite Z.mul_mod,Multiple,Z.mul_0_r,Z.mod_0_l by lia; reflexivity.
  - split; [lia|exact Persistent].
Qed.
Print Assumptions grow_clear_layout.
End AguaLArenaGrowClearLayout.
