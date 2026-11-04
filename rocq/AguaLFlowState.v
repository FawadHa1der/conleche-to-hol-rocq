(** The actual compiler's forward fact map and array minima form a source
    invariant. Its preservation follows from the proved interpreter flow
    theorem, including recursive calls and loops; it assumes no machine run. *)
From Stdlib Require Import Lists.List Bool.Bool.
From ConLeche Require Import AguaL AguaLBce AguaLBceFacts AguaLBceConditions AguaLBceConnect AguaLBcePostContract
  AguaLBcePost AguaLGenErrorContract AguaLCompileContext.
Import ListNotations AguaLBce AguaLBceFacts AguaLBceConditions AguaLBceConnect AguaLBcePostContract
  AguaLBcePost AguaLGenErrorContract AguaLCompileContext.
Set Implicit Arguments.
Module AguaLFlowState.
Definition FlowState c l := FHolds (boundsFacts c) l /\ MinimumFacts (genContext c) l.
Theorem flow_analysis c l : FlowState c l -> Analysis (genContext c) l.
Proof.
  intros [Facts Minimum]; exists (exprContext c),(tMinimum (tab c)),(tRelative (tab c)),(boundsFacts c); auto.
Qed.
Theorem flow_post c p fuel s l l' : FlowState c l -> AguaL.step p (AguaL.exec p fuel) s l=AguaL.Ok (AguaL.Normal,l') ->
  FlowState (withFacts c (postF (boundsFacts c) s)) l'.
Proof.
  intros [Facts Minimum] Run; split.
  - eapply fsound_post; [apply fsound_stepExec|exact Facts|exact Run].
  - unfold MinimumFacts in *; intro a; change (BinInt.Z.le (BinInt.Z.of_nat (tMinimum (tab c) a))
      (BinInt.Z.of_nat (List.length (AguaL.words (AguaL.heap l') a)))).
    destruct (boundsFacts c) as [fa|] eqn:F; [|contradiction].
    pose proof (@fsound_stepExec p fuel s l fa AguaL.Normal l' Run Facts) as Post.
    rewrite (proj2 (post_sizes Post)); apply Minimum.
Qed.
Theorem flow_branch c l condition value : FlowState c l -> AguaL.evalC condition l=AguaL.Ok value ->
  FlowState (withFacts c (option_map (fun f=>condAll f condition value) (boundsFacts c))) l.
Proof.
  intros [Facts Minimum] Eval; split; [|exact Minimum].
  destruct (boundsFacts c) as [fa|]; [|contradiction]; cbn [option_map boundsFacts withFacts FHolds] in *.
  eapply holds_condAll; eauto.
Qed.
Theorem flow_head c l body : FlowState c l -> FlowState (withFacts c (headF (boundsFacts c) body)) l.
Proof. intros [Facts Minimum]; split; [apply fholds_head,Facts|exact Minimum]. Qed.
Theorem flow_head_after c p fuel body l l' signal : FlowState (withFacts c (headF (boundsFacts c) body)) l ->
  AguaL.step p (AguaL.exec p fuel) body l=AguaL.Ok (signal,l') ->
  FlowState (withFacts c (headF (boundsFacts c) body)) l'.
Proof.
  intros [Facts Minimum] Run; split.
  - eapply fholds_head_after; [apply fsound_stepExec|exact Facts|exact Run].
  - unfold MinimumFacts in *; intro a; change (BinInt.Z.le (BinInt.Z.of_nat (tMinimum (tab c) a))
      (BinInt.Z.of_nat (List.length (AguaL.words (AguaL.heap l') a)))).
    destruct (headF (boundsFacts c) body) as [fa|] eqn:F; [|contradiction].
    pose proof (@fsound_stepExec p fuel body l fa signal l' Run Facts) as Post.
    rewrite (proj2 (post_sizes Post)); apply Minimum.
Qed.
Print Assumptions flow_post.
Print Assumptions flow_head_after.
End AguaLFlowState.
