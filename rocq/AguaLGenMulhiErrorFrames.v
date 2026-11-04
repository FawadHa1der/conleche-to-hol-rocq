(** Error propagation through high-half multiplication's actual filtered
    register pools, before executing the multiply when either operand fails. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool.
From ConLeche Require Import X64 X64CompilerBin X64RegisterExit AguaL AguaLExprFacts
  AguaLGen AguaLGenContract AguaLGenMulhi AguaLGenFramedErrorContract AguaLGenErrorFrameCompose.
Import ListNotations X64 X64CompilerBin X64RegisterExit AguaLExprFacts AguaLGen
  AguaLGenContract AguaLGenMulhi AguaLGenFramedErrorContract AguaLGenErrorFrameCompose.
Set Implicit Arguments.
Module AguaLGenMulhiErrorFrames.
Theorem genMulhi_error c w l a b : FramedErrorCorrect c w l a -> FramedErrorCorrect c w l b ->
  forall dst fr d code, (Fails a l \/ Fails b l) ->
  genMulhi (gen c a) (gen c b) dst fr=Some code ->
  Pre c w l d (AguaL.Binary BMulHi a b) dst fr ->
  Layouts (core c) a -> Layouts (core c) b -> Analysis c l ->
  RegExits code "ca_error"%string (allowed dst fr) d.
Proof.
  intros IHA IHB dst fr d code Failure Code P LA LB Analysis.
  destruct (pre_source P) as [FA FB]; destruct (pre_registers P) as [SA SB].
  unfold genMulhi in Code.
  destruct ((regEq dst RAX || containsReg RAX fr) && containsReg RDX fr) eqn:Room; [|discriminate].
  apply andb_true_iff in Room; destruct Room as [Ax Dx]; apply orb_true_iff in Ax; apply containsReg_spec in Dx.
  assert (HasAx : allowed dst fr RAX).
  { unfold allowed; destruct Ax as [Ax|Ax].
    - apply regEq_true in Ax; left; exact Ax.
    - right; apply containsReg_spec,Ax. }
  assert (HasDx : allowed dst fr RDX) by (unfold allowed; right; exact Dx).
  destruct (filter (fun r=>negb (regEq r RAX) && negb (regEq r RDX)) (dst::fr)) as [|tmp rest] eqn:Choice; [discriminate|].
  assert (Tmp : In tmp (dst::fr) /\ tmp<>RAX /\ tmp<>RDX).
  { assert (H : In tmp (filter (fun r=>negb (regEq r RAX) && negb (regEq r RDX)) (dst::fr))) by (rewrite Choice; now left).
    apply filter_In in H; destruct H as [H T]; apply andb_true_iff in T; destruct T as [A B].
    apply negb_true_iff,regEq_false in A; apply negb_true_iff,regEq_false in B; auto. }
  set (af:=filter (fun r=>negb (regEq r RAX)) (dst::fr)) in *.
  set (bf:=filter (fun r=>negb (regEq r RAX) && negb (regEq r tmp)) (dst::fr)) in *.
  destruct (gen c a RAX af) as [ca|] eqn:GA; [|discriminate].
  destruct (gen c b tmp bf) as [cb|] eqn:GB; [|discriminate].
  cbn [obind option_map] in Code; inversion Code; subst code.
  assert (SubA : forall r,allowed RAX af r -> allowed dst fr r).
  { unfold allowed; intros r [E|H]; [subst; exact HasAx|unfold af in H; apply filter_In in H; tauto]. }
  assert (SubB : forall r,allowed tmp bf r -> allowed dst fr r).
  { unfold allowed; intros r [E|H]; [subst; exact (proj1 Tmp)|unfold bf in H; apply filter_In in H; tauto]. }
  assert (NDA : NoDup (RAX::af)).
  { apply filtered_distinct; [exact (pre_distinct P)|]; intros r H; apply negb_true_iff,regEq_false in H; exact H. }
  assert (NDB : NoDup (tmp::bf)).
  { apply filtered_distinct; [exact (pre_distinct P)|]; intros r H; apply andb_true_iff in H.
    destruct H as [_ H]; apply negb_true_iff,regEq_false in H; exact H. }
  eapply generated_pair_error; [exact IHA|exact IHB|exact Failure|exact GA|exact GB|exact P|
    exact FA|exact FB|exact SA|exact SB|exact LA|exact LB|exact Analysis|exact NDA|exact NDB|exact SubA|exact SubB].
Qed.
Print Assumptions genMulhi_error.
End AguaLGenMulhiErrorFrames.
