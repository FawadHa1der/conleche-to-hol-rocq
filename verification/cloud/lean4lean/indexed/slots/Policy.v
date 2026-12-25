(** Before optimizing the graph, isolate the round cut. For public
    success it matters that the preflight accepts the payload. *)
From Stdlib Require Import List Arith Bool Lia NArith.
From LeanPort Require Import Syntax Checker Declarations WhnfPolicy EagerPolicy.
From Joint Require Import Arrows BottomView BottomSelf SeedTower ComposeData ComposeTable ArrowMachine.
From Joint Require ComposePublic ComposeSwitch ComposeThreshold.
From Front Require Import HeadScan HeadDecide.
From Front Require HeadDecision HeadExact.
From Bridge Require CostTable Chronology.
From Count Require Generate Typed.
From Live Require Install.
From Slots Require Implement.
From Peel Require Strip Hidden Expose Admission Mask Family.
Import ListNotations.
Set Implicit Arguments.
Local Unset Lia Cache.

Theorem agree env w ds g x : decide (Strip.erase env) w=Some (ds,[]) ->
  program g x -> length ds<normal_whnf_rounds ->
  forall ps f,whnf_method (checker_mode NormalReduction f env ps) g (wrap w x)=
              whnf_method (checker_mode EagerReduction f env ps) g (wrap w x).
Proof.
  intros hit pg cost ps [|f];[reflexivity|].
  apply HeadDecision.finite_iff in hit as [route _].
  rewrite (@Expose.method NormalReduction _ ps _ _ _ _ f pg route),
          (@Expose.method EagerReduction _ ps _ _ _ _ f pg route).
  change (whnf_round_limit NormalReduction) with normal_whnf_rounds.
  change (whnf_round_limit EagerReduction) with eager_whnf_rounds.
  pose proof (Nat.lt_trans _ _ _ cost ComposeThreshold.limits) as high.
  unfold Expose.answer. destruct ds as [|n ds];[reflexivity|].
  now rewrite (proj2 (Nat.ltb_lt _ _) cost),(proj2 (Nat.ltb_lt _ _) high).
Qed.

Theorem minimum env w ds g x : decide (Strip.erase env) w=Some (ds,[]) ->
  program g x -> core_supported env x=true -> ComposeSwitch.switches env g (wrap w x) ->
  normal_whnf_rounds<=length ds.
Proof.
  intros hit pg ok [no (y & [|f] & h)];[discriminate|].
  apply Nat.nlt_ge. intro small. apply no. exists (S f),y.
  unfold whnf,checker. rewrite HeadExact.supported,ok.
  exact (eq_trans (@agree _ _ _ _ _ hit pg small [] (S f)) h).
Qed.

Lemma graph_path gs w : valid gs -> below (length gs) w ->
  exists ds,length ds=pay (scores gs) w /\ forall a,
  decide (Strip.erase (Hidden.rows a gs)) (map index w)=Some (ds,[]).
Proof.
  intros good vis.
  pose proof (@Implement.width gs good) as ready.
  destruct (@CostTable.public 3 _ _ (map index w) (Install.accept ready))
    as (ds & r & hit & eq).
  rewrite (Typed.word (Typed.entries gs good) vis) in eq. injection eq as len <-.
  exists ds. split;[lia|]. intro a. rewrite Hidden.recover.
  apply (@HeadDecision.local _ _ _ _ hit). intros n _. apply Typed.erase.
Qed.

Lemma external w x : wrap (map index w) x=calls w x.
Proof. induction w as [|j w ih];[reflexivity|]. cbn [map wrap calls]. now rewrite ih. Qed.

Theorem witness gs w : valid gs -> below (length gs) w ->
  normal_whnf_rounds<=pay (scores gs) w -> pay (scores gs) w<eager_whnf_rounds ->
  forall b,Family.site b gs w (ComposePublic.charge b gs w) /\
    ComposeSwitch.switches (Hidden.rows (D b) gs) empty_context (calls w (body (ident b))).
Proof.
  intros good vis low high b. split.
  - unfold Family.site. rewrite Admission.site. auto.
  - destruct (@graph_path gs w good vis) as (ds & len & run).
    pose proof (fun mode f=>@Mask.evaluate _ _ _ ds b mode f (run (D b))) as eval.
    rewrite external,len in eval. split.
    + intros (f & y & yes).
      assert (pub:exists f,whnf f (Hidden.rows (D b) gs) [] empty_context
        (calls w (body (ident b)))=Accept y) by eauto.
      apply ComposeSwitch.normal in pub as [fuel h]. rewrite eval in h.
      change (whnf_round_limit NormalReduction) with normal_whnf_rounds in h.
      rewrite (proj2 (Nat.ltb_ge _ _) low),andb_false_r in h. discriminate.
    + exists (body (ident b)),4. rewrite eval.
      change (whnf_round_limit EagerReduction) with eager_whnf_rounds.
      rewrite (proj2 (Nat.ltb_lt _ _) high). now destruct (pay _ _) as [|[|d]].
Qed.

Print Assumptions agree.
Print Assumptions minimum.
Print Assumptions graph_path.
Print Assumptions external.
Print Assumptions witness.
