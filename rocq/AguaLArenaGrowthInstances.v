(** Nullary and exact-word growth discharge every hash and record/key
    interpretation contract using their concrete record representation. *)
From Stdlib Require Import ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaSchema AguaLArenaRelation AguaLArenaNullaryFind
  AguaLArenaNullaryAppend AguaLArenaWordAppend AguaLArenaGrowHash AguaLArenaReinsertHashPath
  AguaLArenaGrowOriginalModel AguaLArenaGrowthStore.
Import X64Words AguaL AguaLArenaSchema AguaLArenaRelation AguaLArenaNullaryFind AguaLArenaNullaryAppend
  AguaLArenaWordAppend AguaLArenaGrowHash AguaLArenaReinsertHashPath AguaLArenaGrowOriginalModel AguaLArenaGrowthStore.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaGrowthInstances.
Local Opaque U W add mul sub.
Theorem nullary_growth_store A D k schema m mf on persistent scratch tier : SchemaWF schema -> U tier<2 ->
  NullaryStore A D k schema m on persistent scratch -> growModel (slotArray schema) ExactZero tier m=Some mf ->
  NullaryStore A D k schema mf on persistent scratch.
Proof.
  intros WF Tier Rel Run; exact (growth_store A D k schema (fun _ _=>true) (fun _ _ _ _=>True)
    (fun _ _ _=>nullaryHash) (fun _ _ _ key=>key=W 0) m mf on persistent scratch tier ExactZero WF Tier
    (nullary_record_frame A schema) (nullary_key_frame schema) Rel (fun _ _ _ _=>eq_refl) Run).
Qed.
Theorem word_growth_store D k schema m mf on persistent scratch tier : SchemaWF schema -> recordWidth schema=W 1 -> U tier<2 ->
  WordStore D k schema fnvWord m on persistent scratch -> growModel (slotArray schema) ExactWord tier m=Some mf ->
  WordStore D k schema fnvWord mf on persistent scratch.
Proof.
  intros WF Width Tier Rel Run.
  apply (growth_store word D k schema eqb (fun m t i key=>field schema m t i (W 0)=key)
    (fun m t i=>fnvWord (field schema m t i (W 0))) (fun m t i key=>key=field schema m t i (W 0))
    m mf on persistent scratch tier ExactWord WF Tier
    (word_record_frame schema fnvWord Width) (word_key_frame schema fnvWord Width) Rel).
  - intros x q X Key; unfold growthHash; rewrite Key; reflexivity.
  - exact Run.
Qed.
Print Assumptions nullary_growth_store.
Print Assumptions word_growth_store.
End AguaLArenaGrowthInstances.
