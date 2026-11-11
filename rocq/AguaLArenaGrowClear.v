(** Actual setup followed by its clearing loop, with every arithmetic/bounds
    premise discharged from the existing tier layout and source checks. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaSchema AguaLArenaSlots AguaLArenaRelation
  AguaLArenaGrowHeadCode AguaLArenaGrowHeadState AguaLArenaGrowHeadBounds
  AguaLArenaGrowZeroCode AguaLArenaGrowZeroEffect AguaLArenaGrowZeroInterval.
Import ListNotations X64Words AguaL AguaLArenaSchema AguaLArenaSlots AguaLArenaRelation
  AguaLArenaGrowHeadCode AguaLArenaGrowHeadState AguaLArenaGrowHeadBounds
  AguaLArenaGrowZeroCode AguaLArenaGrowZeroEffect AguaLArenaGrowZeroInterval.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaGrowClear.
Definition growClear sa := Seq (growHead sa) (growZeroLoop sa).
Definition ClearPost schema s t :=
  locals t 0=locals s 0 /\ locals t 8=W 0 /\
  U (locals t 7)=U (slotOffset (slotArray schema) (heap s) (locals s 0))+2+
    4*U (slotCount (slotArray schema) (heap s) (locals s 0)) /\
  ZeroRange (tierA (slotArray schema) (locals s 0)) (heap (growHeadState (slotArray schema) s)) (heap t)
    (U (slotOffset (slotArray schema) (heap s) (locals s 0))+2+2*U (slotCount (slotArray schema) (heap s) (locals s 0)))
    (U (slotOffset (slotArray schema) (heap s) (locals s 0))+2+4*U (slotCount (slotArray schema) (heap s) (locals s 0))).
Local Opaque U W.
Theorem grow_clear_success p fuel schema s r t : TierLayout schema (heap s) (locals s 0) ->
  exec p fuel (growClear (slotArray schema)) s=Ok (r,t) -> r=Normal /\ ClearPost schema s t.
Proof.
  intros Layout Run; destruct fuel as [|fuel]; [discriminate|].
  change (step p (exec p fuel) (growClear (slotArray schema)) s=Ok (r,t)) in Run.
  cbn [growClear step] in Run.
  destruct (step p (exec p fuel) (growHead (slotArray schema)) s) as [[signal mid]|err] eqn:Head;
    cbn [bind] in Run; [|discriminate].
  destruct (grow_head_bounds p (exec p fuel) schema s signal mid Layout Head)
    as [Signal [State [Tier [Cursor [Count [Wrap Room]]]]]]; subst signal.
  change (exec p (Datatypes.S fuel) (growZeroLoop (slotArray schema)) mid=Ok (r,t)) in Run.
  destruct (grow_zero_effect p (Datatypes.S fuel) (slotArray schema) mid r t Run Wrap Room)
    as [Signal [Zero [End [Frame Effect]]]].
  split; [exact Signal|]; unfold ClearPost; split.
  - rewrite Frame by discriminate; exact Tier.
  - split; [exact Zero|]; split.
    + rewrite End,Cursor,Count; lia.
    + rewrite Tier,Cursor,Count,State in Effect.
      replace (U (slotOffset (slotArray schema) (heap s) (locals s 0))+2+
        4*U (slotCount (slotArray schema) (heap s) (locals s 0))) with
        (U (slotOffset (slotArray schema) (heap s) (locals s 0))+2+
        2*U (slotCount (slotArray schema) (heap s) (locals s 0))+
        2*U (slotCount (slotArray schema) (heap s) (locals s 0))) by lia.
      exact Effect.
Qed.
Print Assumptions grow_clear_success.
End AguaLArenaGrowClear.
