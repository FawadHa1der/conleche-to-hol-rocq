(** The exact physical frame used by the pinned slot-growth invariants:
    only one word array may change, and no array length changes. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import AguaL AguaLBceState AguaLArenaWriteRecord.
Import AguaL AguaLBceState AguaLArenaWriteRecord.
Unset Implicit Arguments.
Module AguaLArenaGrowthFrame.
Record GrowthFrame a m m' : Prop := {
  growth_words : forall b,b<>a -> words m' b=words m b;
  growth_bytes : forall b,bytes m' b=bytes m b;
  growth_globals : forall g,globals m' g=globals m g;
  growth_sizes : forall b,List.length (words m' b)=List.length (words m b)
}.
Theorem growth_frame_refl a m : GrowthFrame a m m.
Proof. constructor; intros; reflexivity. Qed.
Theorem growth_frame_trans a m n o : GrowthFrame a m n -> GrowthFrame a n o -> GrowthFrame a m o.
Proof.
  intros [A B C D] [E F G H]; constructor; intros.
  - rewrite E,A by assumption; reflexivity.
  - rewrite F,B; reflexivity.
  - rewrite G,C; reflexivity.
  - rewrite H,D; reflexivity.
Qed.
Theorem growth_frame_store a m i v : GrowthFrame a m (set64 m a i v).
Proof. constructor; intros; [apply words_set64_other; assumption|reflexivity|reflexivity|apply size_set64]. Qed.
Theorem growth_frame_write a m m' i v : GrowthFrame a m m' -> GrowthFrame a m (set64 m' a i v).
Proof. intro Frame; eapply growth_frame_trans; [exact Frame|apply growth_frame_store]. Qed.
Print Assumptions growth_frame_store.
End AguaLArenaGrowthFrame.
