(** Physical frame outside a constructor's record/slot arrays and two counters. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLBceState AguaLArenaMemory AguaLArenaWriteRecord.
Import ListNotations X64Words AguaL AguaLBceState AguaLArenaMemory AguaLArenaWriteRecord.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaProtectedMemory.
Record StoreFrame ra sa ca m m' : Prop := {
  frame_arrays : forall a,arr a<>ra -> arr a<>sa -> a<>tier0 1 -> words m' a=words m a;
  frame_control : forall i,i<>ca -> i<>add ca (W 1) -> readWord m' (tier0 1) i=readWord m (tier0 1) i;
  frame_bytes : forall a,bytes m' a=bytes m a;
  frame_globals : forall g,globals m' g=globals m g;
  frame_sizes : forall a,List.length (words m' a)=List.length (words m a)
}.
Theorem store_frame_refl ra sa ca m : StoreFrame ra sa ca m m.
Proof. constructor; intros; reflexivity. Qed.
Theorem store_frame_trans ra sa ca a b c : StoreFrame ra sa ca a b -> StoreFrame ra sa ca b c -> StoreFrame ra sa ca a c.
Proof.
  intros [A B C D E] [F G H I J]; constructor; intros.
  - rewrite F,A by assumption; reflexivity.
  - rewrite G,B by assumption; reflexivity.
  - rewrite H,C; reflexivity.
  - rewrite I,D; reflexivity.
  - rewrite J,E; reflexivity.
Qed.
Theorem store_frame_counter ra sa ca m i v : (i=ca \/ i=add ca (W 1)) ->
  StoreFrame ra sa ca m (set64 m (tier0 1) i v).
Proof.
  intro Index; constructor.
  - intros a R S C; apply words_set64_other; exact C.
  - intros j C0 C1; apply read_word_set64_index; destruct Index as [-> | ->]; congruence.
  - reflexivity.
  - reflexivity.
  - intros; apply size_set64.
Qed.
Theorem store_frame_tier ra sa ca m a tier i v : ra<>1%nat -> sa<>1%nat -> (a=ra \/ a=sa) ->
  StoreFrame ra sa ca m (set64 m (tierA a tier) i v).
Proof.
  intros R S Array; constructor.
  - intros b BR BS BC; apply words_set64_other; intro Eq; apply (f_equal arr) in Eq;
      cbn [tierA arr] in Eq; destruct Array; congruence.
  - intros j C0 C1; apply read_word_set64_other; intro Eq; apply (f_equal arr) in Eq;
      cbn [tierA tier0 arr] in Eq; destruct Array; congruence.
  - reflexivity.
  - reflexivity.
  - intros; apply size_set64.
Qed.
Print Assumptions store_frame_tier.
End AguaLArenaProtectedMemory.
