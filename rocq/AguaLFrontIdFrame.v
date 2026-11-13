(** The exact front-end name/level ID layout is disjoint from every arena
    constructor. ID writes may change their two prefix counters, but retain
    the control reads needed by all complete hash-cons store invariants. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words AguaL AguaLBceState AguaLArenaMemory AguaLArenaWriteRecord
  AguaLArenaSchema AguaLArenaSchemas AguaLArenaLevelPhysical AguaLArenaStoreReadFrame
  AguaLArenaReadFrameStores AguaLArenaNameLevelState.
Import ListNotations X64Words AguaL AguaLBceState AguaLArenaMemory AguaLArenaWriteRecord
  AguaLArenaSchema AguaLArenaSchemas AguaLArenaLevelPhysical AguaLArenaStoreReadFrame
  AguaLArenaReadFrameStores AguaLArenaNameLevelState.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontIdFrame.
Definition FrontIdArray a := In a [64;65;72;73]%nat.
Definition FrontIdCounter i := In i [W 65;W 67;W 70;W 71].
Record FrontIdFrame m mf : Prop := {
  front_id_arrays : forall a,~FrontIdArray (arr a) -> a<>tier0 1 -> words mf a=words m a;
  front_id_control : forall i,~FrontIdCounter i -> readWord mf (tier0 1) i=readWord m (tier0 1) i;
  front_id_sizes : forall a,List.length (words mf a)=List.length (words m a)
}.
Theorem front_id_frame_refl m : FrontIdFrame m m.
Proof. constructor;intros;reflexivity. Qed.
Theorem front_id_frame_trans a b c : FrontIdFrame a b -> FrontIdFrame b c -> FrontIdFrame a c.
Proof.
  intros [A B C] [D E F]; constructor;intros; [rewrite D,A by assumption|rewrite E,B by assumption|rewrite F,C];reflexivity.
Qed.
Theorem front_id_frame_word m a i v : FrontIdArray (arr a) -> FrontIdFrame m (set64 m a i v).
Proof.
  intro Allowed; constructor.
  - intros b Outside Ctl; apply words_set64_other; intro Same;subst b;contradiction.
  - intros j Other; apply read_word_set64_other; intro Same;subst a;cbn [arr tier0] in Allowed.
    unfold FrontIdArray in Allowed;simpl in Allowed;intuition discriminate.
  - intro b;apply size_set64.
Qed.
Theorem front_id_frame_half m a i v : FrontIdArray (arr a) -> FrontIdFrame m (set32 m a i v).
Proof. intro Allowed;unfold set32;apply front_id_frame_word;exact Allowed. Qed.
Theorem front_id_frame_counter m i v : FrontIdCounter i -> FrontIdFrame m (set64 m (tier0 1) i v).
Proof.
  intro Allowed;constructor.
  - intros b Outside Ctl;apply words_set64_other;exact Ctl.
  - intros j Other;apply read_word_set64_index;intro Equal;subst j;contradiction.
  - intro b;apply size_set64.
Qed.
Theorem front_id_store_frame c m mf : FrontIdFrame m mf -> StoreReadFrame (constructorSchema c) m mf.
Proof.
  intros [Arrays Control Sizes];constructor.
  - apply Sizes.
  - apply Control;unfold FrontIdCounter;simpl;intuition discriminate.
  - apply Control;unfold FrontIdCounter;simpl;intuition discriminate.
  - intros t Tier;destruct (tier_word_cases t Tier) as [T|T];subst t;unfold count;
      destruct c;apply Control;unfold FrontIdCounter;simpl;intuition discriminate.
  - intro t;split.
    + apply Arrays.
      * destruct c;unfold FrontIdArray;cbn [arr tierA constructorSchema recordArray];simpl;intuition discriminate.
      * intro Same;apply (f_equal arr) in Same;destruct c;discriminate.
    + apply Arrays.
      * destruct c;unfold FrontIdArray;cbn [arr tierA constructorSchema slotArray];simpl;intuition discriminate.
      * intro Same;apply (f_equal arr) in Same;destruct c;discriminate.
Qed.
Theorem front_id_shared_state names levels m mf : FrontIdFrame m mf ->
  NameLevelState names levels m -> NameLevelState names levels mf.
Proof.
  intros Frame State;eapply (name_level_state_read_frame names levels m mf).
  - intro c;apply front_id_store_frame;exact Frame.
  - apply (front_id_arrays _ _ Frame); [unfold FrontIdArray;simpl;intuition discriminate|discriminate].
  - apply (front_id_arrays _ _ Frame); [unfold FrontIdArray;simpl;intuition discriminate|discriminate].
  - intro t;apply (front_id_arrays _ _ Frame); [unfold FrontIdArray;cbn [arr tierA];simpl;intuition discriminate|intro E;apply (f_equal arr) in E;discriminate].
  - intro t;apply (front_id_arrays _ _ Frame); [unfold FrontIdArray;cbn [arr tierA];simpl;intuition discriminate|intro E;apply (f_equal arr) in E;discriminate].
  - intro t;apply (front_id_arrays _ _ Frame); [unfold FrontIdArray;cbn [arr tierA];simpl;intuition discriminate|intro E;apply (f_equal arr) in E;discriminate].
  - exact State.
Qed.
Print Assumptions front_id_frame_half.
Print Assumptions front_id_shared_state.
End AguaLFrontIdFrame.
