(** Complete byte/global/length and external-array frame, including all
    nineteen slot arrays, CTL, and PT0. No old live-scratch-slice frame. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words AguaL AguaLBceState AguaLArenaMemory
  AguaLArenaGrowZeroMemory AguaLArenaScratchResetCode AguaLArenaScratchResetMemory.
Import ListNotations X64Words AguaL AguaLBceState AguaLArenaMemory
  AguaLArenaGrowZeroMemory AguaLArenaScratchResetCode AguaLArenaScratchResetMemory.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaScratchResetFrame.
Definition ScratchFrame m t :=
  (forall a,List.length(words t a)=List.length(words m a)) /\
  (forall a,bytes t a=bytes m a) /\
  (forall g,globals t g=globals m g) /\
  (forall a,a<>tier0 1 -> a<>tier0 62 ->
    (forall sa,In sa scratchSlots -> a<>tierA sa (W 1)) -> words t a=words m a).
Lemma scratch_vac_list_frame arrays m :
  (forall a,List.length(words(scratchVacList arrays m)a)=List.length(words m a)) /\
  (forall a,bytes(scratchVacList arrays m)a=bytes m a) /\
  (forall g,globals(scratchVacList arrays m)g=globals m g) /\
  (forall a,(forall sa,In sa arrays -> a<>tierA sa(W 1)) ->
    words(scratchVacList arrays m)a=words m a).
Proof.
  revert m;induction arrays as[|sa rest IH];intro m.
  - repeat split;intros;reflexivity.
  - cbn[scratchVacList].
    destruct(IH(scratchVacMemory sa m))as[TS[TB[TG TO]]].
    unfold scratchVacMemory in *.
    destruct(scratch_zero_memory_frame sa
      (Z.to_nat(U(X64CompilerBin.X64CompilerBin.evalBin X64CompilerBin.X64CompilerBin.BShr
        (AguaLArenaSlots.AguaLArenaSlots.slotCount sa m(W 1))(W 2))))
      (W 1)(AguaLArenaSlots.AguaLArenaSlots.slotStart sa m(W 1))m)as[HS[HB[HG HO]]].
    split;[intro a;now rewrite TS,HS|].
    split;[intro a;now rewrite TB,HB|].
    split;[intro g;now rewrite TG,HG|].
    intros a Outside;rewrite TO;[apply HO;apply Outside;now left|].
    intros b B;apply Outside;now right.
Qed.
Lemma scratch_vac_ctl arrays m : words(scratchVacList arrays m)(tier0 1)=words m(tier0 1).
Proof.
  apply(proj2(proj2(proj2(scratch_vac_list_frame arrays m)))).
  intros sa _;change(Tiered 1 false<>Tiered sa true);discriminate.
Qed.
Lemma scratch_vac_pt0 arrays m : words(scratchVacList arrays m)(tier0 62)=words m(tier0 62).
Proof.
  apply(proj2(proj2(proj2(scratch_vac_list_frame arrays m)))).
  intros sa _;change(Tiered 62 false<>Tiered sa true);discriminate.
Qed.
Lemma scratch_frame_refl m : ScratchFrame m m.
Proof. repeat split;intros;reflexivity. Qed.
Lemma scratch_frame_trans m t u : ScratchFrame m t -> ScratchFrame t u -> ScratchFrame m u.
Proof.
  intros[AS[AB[AG AO]]][BS[BB[BG BO]]];split;[intro a;now rewrite BS,AS|].
  split;[intro a;now rewrite BB,AB|].
  split;[intro g;now rewrite BG,AG|].
  intros a C P S;rewrite BO,AO by assumption;reflexivity.
Qed.
Lemma scratch_frame_ctl m index value : ScratchFrame m(set64 m(tier0 1)index value).
Proof.
  split;[intro a;apply size_set64|];split;[intro a;reflexivity|].
  split;[intro g;reflexivity|];intros a C P S;cbn[set64 words].
  destruct(tierEq a(tier0 1))eqn:E;[|reflexivity].
  apply AguaLBceFacts.AguaLBceFacts.tierEq_eq in E;contradiction.
Qed.
Lemma scratch_frame_pt0 m value : ScratchFrame m(set64 m(tier0 62)(W 0)value).
Proof.
  split;[intro a;apply size_set64|];split;[intro a;reflexivity|].
  split;[intro g;reflexivity|];intros a C P S;cbn[set64 words].
  destruct(tierEq a(tier0 62))eqn:E;[|reflexivity].
  apply AguaLBceFacts.AguaLBceFacts.tierEq_eq in E;contradiction.
Qed.
Lemma scratch_zero_ctl_frame controls m : ScratchFrame m(scratchZeroCtlMemory controls m).
Proof.
  revert m;induction controls as[|index rest IH];intro m;[apply scratch_frame_refl|].
  cbn[scratchZeroCtlMemory];eapply scratch_frame_trans;[apply scratch_frame_ctl|apply IH].
Qed.
Theorem scratch_reset_frame m f : ScratchFrame m(scratchResetMemory m f).
Proof.
  assert(Pre:ScratchFrame m(scratchPreMemory m)).
  { unfold scratchPreMemory;destruct(U scratchLimit<=?U(readWord m(tier0 1)(W 62))).
    - eapply scratch_frame_trans;[|apply scratch_frame_ctl].
      destruct(scratch_vac_list_frame scratchSlots m)as[S[B[G O]]].
      repeat split;try assumption;intros a C P Outside;apply O;exact Outside.
    - apply scratch_frame_refl. }
  assert(A:forall x,ScratchFrame x(scratchMemoryA x f)).
  { intro x;unfold scratchMemoryA;eapply scratch_frame_trans;[apply scratch_frame_ctl|].
    eapply scratch_frame_trans;[apply scratch_frame_ctl|apply scratch_zero_ctl_frame]. }
  assert(Top:forall x,ScratchFrame x(scratchTopMemory x f)).
  { intro x;unfold scratchTopMemory;eapply scratch_frame_trans;[|apply scratch_frame_ctl].
    unfold scratchSavedMemory;destruct(eqb _ _);[apply scratch_frame_pt0|apply scratch_frame_refl]. }
  unfold scratchResetMemory,scratchTailMemory.
  eapply scratch_frame_trans;[exact Pre|].
  eapply scratch_frame_trans;[apply A|apply Top].
Qed.
End AguaLArenaScratchResetFrame.
Print Assumptions AguaLArenaScratchResetFrame.scratch_reset_frame.
