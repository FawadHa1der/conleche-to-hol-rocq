(** A single joint certificate per emitted shape, including all widths,
    signed branch targets and the scaled index. The five final checks
    use the same current-memory rule. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64MemoryFrames
  X64SetupStoreBytes X64CheckACapBytes X64CapBodyGroups X64CapBodyBytes
  X64CapTailRun X64CapNumericSeries.
Import ListNotations X64Words X64 X64Memory X64MemoryFrames
  X64SetupStoreBytes X64CheckACapBytes X64CapBodyGroups X64CapBodyBytes
  X64CapTailRun X64CapNumericSeries.
Open Scope string_scope.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module X64CapNumericGroups.

(** Consume only the next loaded prefix. All four cases finish by checking
    the signed JBE target at the end of the actual emitted group. *)
Local Ltac take_joint encoding :=
  cbn [List.app];
  lazymatch goal with
  | Loaded : Located ?b ?m ?p ?xs |- JointSeries ?b ?p ((?op,?width)::?ops) ?m =>
      eapply (joint_slice b p m xs op width ops);
        [eapply encoding; eassumption|exact Loaded|intro]
  end.
Local Ltac close_joint :=
  eapply joint_cons;
  [eapply joint_loaded;
    [eapply joint_branch;
      [eassumption|rewrite !offset_add; rewrite (offset_relative _ _ 6 _); eassumption]
    |eassumption]
  |constructor].

Theorem group_joint b p g m :
  signed32 (disp32 g) -> signed32 (rel32 g) ->
  W (U p + Z.of_nat (groupWidth g) + rel32 g) = abortPC b ->
  Located b m p (groupBytes g) -> JointSeries b p (groupInstructions g) m.
Proof.
  intros Disp Rel Target Loaded.
  assert (Limit : 0 <= groupLimit g < halfModulus).
  { unfold groupLimit, halfModulus. destruct (subtract18 g); lia. }
  destruct g as [high cons disp rel]. destruct high,cons;
    cbn [groupBytes groupInstructions groupWidth groupLimit operandBytes operandInstructions
      highTier subtract18 disp32 rel32] in Disp,Rel,Target,Limit,Loaded |- *.
  all: unfold groupInstructions, operandInstructions; cbn [highTier subtract18 disp32 groupLimit List.app].
  all: take_joint joint_reason; take_joint joint_limit.
  - take_joint joint_tier_move. take_joint joint_tier_mask.
    take_joint joint_load_tier. take_joint joint_subtract18.
    take_joint joint_compare_rcx. close_joint.
  - take_joint joint_tier_move. take_joint joint_tier_mask.
    take_joint joint_load_tier. take_joint joint_compare_rcx. close_joint.
  - take_joint joint_load_low. take_joint joint_subtract18.
    take_joint joint_compare_rcx. close_joint.
  - take_joint joint_compare_low. close_joint.
Qed.

Corollary slot_joint b t off g s m :
  slotMatches t off g s -> Located b m (bodyPC b off) (groupBytes g) ->
  JointSeries b (bodyPC b off) (groupInstructions g) m.
Proof.
  intros Match Loaded. apply group_joint.
  - exact (sm_disp_fit t off g s Match).
  - exact (sm_rel_fit t off g s Match).
  - rewrite body_relative. unfold abortPC. f_equal.
    pose proof (sm_target t off g s Match) as Target.
    rewrite Nat2Z.inj_add in Target. lia.
  - exact Loaded.
Qed.

Local Ltac take_joint_tail encoding :=
  cbn [List.app];
  match goal with
  | H : Located ?b ?m ?p ?xs |- JointSeries ?b ?p ((?op,?width)::?rest) ?m =>
      eapply (joint_slice b p m xs op width rest);
        [eapply encoding; eassumption|exact H|intro]
  end.

Lemma minimum_joint b p m :
  W (U p + 24 + (-68586)) = abortPC b ->
  Located b m p minimumGuardBytes -> JointSeries b p (immediateGuard 2936 256 11 CB) m.
Proof.
  intros Target Loaded. unfold immediateGuard.
  assert (Fit : signed32 2936) by (unfold signed32; lia).
  take_joint_tail joint_reason. take_joint_tail joint_minimum.
  eapply joint_cons; [|constructor].
  eapply joint_loaded with (xs:=bodyBelowBytes (-68586)); [|eassumption].
  apply joint_below; [unfold signed32; lia|].
  rewrite offset_add, (offset_relative _ _ 6 _). exact Target.
Qed.

Lemma nonzero_joint b p m z rel :
  signed32 z -> signed32 rel -> W (U p + 21 + rel) = abortPC b ->
  Located b m p (nonzeroGuardBytes z rel) -> JointSeries b p (immediateGuard z 0 8 CE) m.
Proof.
  intros Fit Rel Target Loaded. unfold immediateGuard.
  take_joint_tail joint_reason. take_joint_tail joint_nonzero.
  eapply joint_cons; [|constructor].
  eapply joint_loaded with (xs:=bodyEqualBytes rel); [|eassumption].
  apply joint_equal; [exact Rel|].
  rewrite offset_add, (offset_relative _ _ 6 _). exact Target.
Qed.

Lemma pool_joint b p m (high : bool) rel :
  signed32 rel -> W (U p + (if high then 45 else 30) + rel) = abortPC b ->
  Located b m p (poolGuardBytes high rel) -> JointSeries b p (poolGuard high) m.
Proof.
  intros Rel Target Loaded.
  assert (Disp : signed32 1496) by (unfold signed32; lia).
  assert (Limit : 0 <= 1099511627776 < halfModulus) by (unfold halfModulus; lia).
  destruct high; unfold poolGuard, operandInstructions; cbn [List.app] in Target |- *.
  all: take_joint_tail joint_reason; take_joint_tail joint_limit.
  - take_joint_tail joint_tier_move. take_joint_tail joint_tier_mask.
    take_joint_tail joint_load_tier. take_joint_tail joint_compare_rcx.
    eapply joint_cons; [|constructor].
    eapply joint_loaded with (xs:=branchBytes rel); [|eassumption].
    apply joint_branch; [exact Rel|]. rewrite !offset_add, (offset_relative _ _ 6 _).
    exact Target.
  - take_joint_tail joint_compare_low.
    eapply joint_cons; [|constructor].
    eapply joint_loaded with (xs:=branchBytes rel); [|eassumption].
    apply joint_branch; [exact Rel|]. rewrite !offset_add, (offset_relative _ _ 6 _).
    exact Target.
Qed.

Lemma cap_tail_joint b m :
  Located b m (bodyPC b 6453) capTailBytes ->
  JointSeries b (bodyPC b 6453) (immediateGuard 2936 256 11 CB) m /\
  JointSeries b (bodyPC b 6477) (immediateGuard 2424 0 8 CE) m /\
  JointSeries b (bodyPC b 6498) (immediateGuard 2432 0 8 CE) m /\
  JointSeries b (bodyPC b 6519) (poolGuard false) m /\
  JointSeries b (bodyPC b 6549) (poolGuard true) m.
Proof.
  intro Loaded. unfold capTailBytes in Loaded.
  destruct (located_split _ _ _ _ _ Loaded) as [A Rest]. rewrite body_shift in Rest.
  destruct (located_split _ _ _ _ _ Rest) as [B More]. rewrite body_shift in More.
  destruct (located_split _ _ _ _ _ More) as [C Both]. rewrite body_shift in Both.
  destruct (located_split _ _ _ _ _ Both) as [D E]. rewrite body_shift in E.
  split; [|split; [|split; [|split]]].
  - apply minimum_joint; [apply tail_target; vm_compute; reflexivity|exact A].
  - eapply nonzero_joint with (rel:= -68607);
      [unfold signed32; lia|unfold signed32; lia|apply tail_target; vm_compute; reflexivity|exact B].
  - eapply nonzero_joint with (rel:= -68628);
      [unfold signed32; lia|unfold signed32; lia|apply tail_target; vm_compute; reflexivity|exact C].
  - eapply pool_joint with (rel:= -68658);
      [unfold signed32; lia|apply tail_target; vm_compute; reflexivity|exact D].
  - eapply pool_joint with (rel:= -68703);
      [unfold signed32; lia|apply tail_target; vm_compute; reflexivity|exact E].
Qed.

End X64CapNumericGroups.
