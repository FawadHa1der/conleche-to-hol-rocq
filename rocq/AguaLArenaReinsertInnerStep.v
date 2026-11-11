(** Full actual marked-entry iteration: budget/unmark/key/hash setup,
    checked wrapped probe and keep/move/swap placement, composed without
    hypothesizing the desired refinement. *)
From Stdlib Require Import ZArith.ZArith Bool.Bool Arith.PeanoNat.
From ConLeche Require Import X64Words AguaL AguaLArenaGrowPrepareCode AguaLArenaGrowSweepModel
  AguaLArenaReinsertPickCode AguaLArenaReinsertPickRun AguaLArenaReinsertPickFacts
  AguaLArenaReinsertProbeCode AguaLArenaReinsertProbeLoop AguaLArenaReinsertPlaceModel AguaLArenaReinsertPlaceRun
  AguaLArenaReinsertInnerModel AguaLArenaReinsertInnerCode.
Import X64Words AguaL AguaLArenaGrowPrepareCode AguaLArenaGrowSweepModel
  AguaLArenaReinsertPickCode AguaLArenaReinsertPickRun AguaLArenaReinsertPickFacts
  AguaLArenaReinsertProbeCode AguaLArenaReinsertProbeLoop AguaLArenaReinsertPlaceModel AguaLArenaReinsertPlaceRun
  AguaLArenaReinsertInnerModel AguaLArenaReinsertInnerCode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaReinsertInnerStep.
Definition innerProbeAt sa kind s := innerProbe kind (tierA sa (locals s 0)) (locals s 1)
  (locals s 5) (locals s 14) (locals s 3) (heap s).
Definition innerPlaceAt sa s j := innerPlace (tierA sa (locals s 0)) (locals s 5) (locals s 3) j (locals s 9) (heap s).
Definition InnerFrame s t := forall j,j<>6%nat -> j<>7%nat -> j<>8%nat -> j<>9%nat -> j<>10%nat -> j<>11%nat ->
  j<>12%nat -> j<>13%nat -> j<>15%nat -> j<>16%nat -> j<>17%nat -> locals t j=locals s j.
Local Opaque U W add sub mul.
Theorem inner_step_success p fuel sa kind s r t : step p (exec p fuel) (innerBody sa kind) s=Ok (r,t) ->
  U (locals s 8)<>0 /\ r=Normal /\
  (exists j,innerProbeAt sa kind s=Some j /\ (heap t,locals t 9)=innerPlaceAt sa s j) /\
  locals t 8=sub (locals s 8) (W 1) /\ InnerFrame s t.
Proof.
  intro Run; cbn [innerBody step] in Run.
  destruct (step p (exec p fuel) (pickBody sa kind) s) as [[signal first]|err] eqn:Pick;
    cbn [bind] in Run; [|discriminate].
  destruct (pick_body_success p (exec p fuel) sa kind s signal first Pick) as [Budget [Signal State]]; subst signal first.
  destruct (step p (exec p fuel) (reinsertProbeLoop sa) (pickState sa kind s)) as [[signal mid]|err] eqn:Probe;
    cbn [bind] in Run; [|discriminate].
  change (exec p (Datatypes.S fuel) (reinsertProbeLoop sa) (pickState sa kind s)=Ok (signal,mid)) in Probe.
  destruct (reinsert_probe_success p (Datatypes.S fuel) sa (pickState sa kind s) signal mid Probe)
    as [Signal [Heap [Frame [ProbeModel Stopped]]]]; subst signal.
  destruct (reinsert_place_success p (exec p fuel) sa mid r t Run) as [Signal [PlaceModel PlaceFrame]].
  assert (ModelProbe:innerProbeAt sa kind s=Some (locals mid 12)).
  { unfold reinsertProbeAt in ProbeModel; rewrite pick_heap,pick_home,pick_probe_zero,!pick_other in ProbeModel by discriminate.
    exact ProbeModel. }
  assert (ModelPlace:reinsertPlacementAt sa mid=innerPlaceAt sa s (locals mid 12)).
  { unfold reinsertPlacementAt,innerPlaceAt,innerPlace; rewrite Heap,
      (Frame 0%nat),(Frame 5%nat),(Frame 3%nat),(Frame 9%nat),(Frame 10%nat) by discriminate.
    rewrite pick_heap,pick_value,pick_key,!pick_other by discriminate; reflexivity. }
  split; [exact Budget|]; split; [exact Signal|]; split.
  - exists (locals mid 12); split; [exact ModelProbe|rewrite PlaceModel; exact ModelPlace].
  - split.
    + rewrite (PlaceFrame 8%nat),(Frame 8%nat) by discriminate; apply pick_count.
    + unfold InnerFrame; intros; rewrite PlaceFrame,Frame,pick_other by assumption; reflexivity.
Qed.
Print Assumptions inner_step_success.
End AguaLArenaReinsertInnerStep.
