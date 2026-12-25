(** Sharp row and width costs in the typed, one-tag construction.
    The switch below compares public whnf with the eager method. *)
From Stdlib Require Import List Arith Lia Bool NArith.
From LeanPort Require Import Syntax Checker WhnfPolicy EagerPolicy.
From Joint Require Import Arrows BottomWorld BottomView BottomSelf SeedTower ComposeData ComposeTable.
From Joint Require ComposeImage ComposeSwitch.
From Count Require Limits.
From Live Require Import Gates.
From Live Require Boundaries.
From Bridge Require Double.
From Peel Require Strip Hidden Mask Family Free Width Six.
Import ListNotations.
Set Implicit Arguments.
Local Unset Lia Cache.

Lemma targets k n :
  Family.together k n Boundaries.targets <-> Mask.realizes k n Boundaries.targets.
Proof. rewrite Family.shared,Mask.exact. split;[tauto|intro fit;split;[exact Boundaries.positive|auto]]. Qed.

Theorem minimum n : (exists k,Family.together k n Boundaries.targets) <-> 5<=n.
Proof.
  rewrite <-Free.boundaries. split;intros [k h];exists k;now apply targets.
Qed.

Theorem five k : Family.together k 5 Boundaries.targets <-> (99998<=N.of_nat k)%N.
Proof. rewrite targets. apply Width.exact. Qed.

Lemma two k d : Family.together k 2 (eq d) <-> 0<d /\ d<=S k.
Proof.
  rewrite Family.shared. split.
  - intros [pos (t & ok & size & all)]. split;[now apply pos|].
    pose proof (all d eq_refl) as hit. clear all.
    inversion ok as [|a xs good bound sub];subst.
    + destruct hit as [<-|[]]. lia.
    + assert (tiny:forall x,In x a -> x<=1).
      { inversion good as [|b ys prev w sub'];subst.
        - intros x [<-|[]]. lia.
        - destruct b as [|i [|j b]];[inversion prev| |cbn [length] in size;lia].
          inversion prev;subst;[|match goal with H:circuit _ [] |- _=>inversion H end].
          rewrite (Free.zeros sub'). intros x [<-|[<-|[]]];lia. }
      destruct hit as [<-|m];[pose proof (@Width.small _ (fun x h=>tiny x (sub x h)))|specialize (tiny d m)];lia.
  - intros [pos upper]. split;[intros x <-;assumption|].
    exists [d;1;0]. split;[|split;[constructor|intros x <-;now left]].
    apply Width.put with (xs:=repeat 1 (d-1)).
    + exact (@gate k [0] [] (initial k) (Nat.le_0_l _) (fun _ h=>False_rect _ h)).
    + rewrite repeat_length. lia.
    + intros x h. apply repeat_spec in h. subst. now left.
    + rewrite Free.copies. lia.
Qed.

Lemma window gs j ds d b : Family.instance gs j ds d ->
  (ComposeSwitch.switches (Hidden.rows (D b) gs) empty_context (calls [j] (body (ident b))) <->
    normal_whnf_rounds<=d /\ d<eager_whnf_rounds).
Proof.
  intros (_ & _ & all). destruct (all b) as (_ & _ & _ & eval).
  assert (fee:(Mask.fee d<=?4)=true) by now destruct d as [|[|d]].
  unfold ComposeSwitch.switches. split.
  - intros [no (y & f & yes)]. split.
    + apply Nat.nlt_ge. intro small. apply no.
      assert (hit: ComposeImage.returns NormalReduction (Hidden.rows (D b) gs)
        [] empty_context (calls [j] (body (ident b))) (body (ident b))).
      { exists 4. rewrite eval,fee.
        change (whnf_round_limit NormalReduction) with normal_whnf_rounds.
        now rewrite (proj2 (Nat.ltb_lt _ _) small). }
      apply ComposeSwitch.normal in hit as [fuel hit]. eauto.
    + rewrite eval in yes. destruct ((_<=?_) && (_<?_)) eqn:paid;[|discriminate].
      apply andb_true_iff in paid as [_ paid]. now apply Nat.ltb_lt in paid.
  - intros [low high]. split.
    + intros (f & y & hit).
      assert (pub:exists f,whnf f (Hidden.rows (D b) gs) [] empty_context
        (calls [j] (body (ident b)))=Accept y) by eauto.
      apply ComposeSwitch.normal in pub as [fuel yes]. rewrite eval in yes.
      change (whnf_round_limit NormalReduction) with normal_whnf_rounds in yes.
      rewrite (proj2 (Nat.ltb_ge _ _) low),andb_false_r in yes. discriminate.
    + exists (body (ident b)),4. rewrite eval,fee.
      change (whnf_round_limit EagerReduction) with eager_whnf_rounds.
      now rewrite (proj2 (Nat.ltb_lt _ _) high).
Qed.

Theorem six k : Family.together k 6 Boundaries.targets <-> 329<=k.
Proof. rewrite targets. apply Six.exact. Qed.

Definition separation k :=
  exists gs j ds d,length gs=2 /\
    (forall b,let e:=Hidden.rows (D b) gs in
      Bridge.Double.arity e 0 /\ Bridge.Double.arity (Strip.erase e) k) /\
    Family.instance gs j ds d /\
    forall b,ComposeSwitch.switches (Hidden.rows (D b) gs) empty_context
      (calls [j] (body (ident b))).

Theorem sharp k : separation k <-> (99999<=N.of_nat k)%N.
Proof.
  split.
  - intros (gs & j & ds & d & size & widths & run & diff).
    pose proof (proj1 (@window _ _ _ _ (leaf 0) run) (diff (leaf 0))) as [lo hi].
    assert (both:Family.together k 2 (eq d)).
    { exists gs. split;[assumption|]. split;[assumption|]. split.
      - destruct run as (_ & [ok _] & _). assumption.
      - intros x <-. now exists j,ds. }
    apply two in both. pose proof Limits.normal_cost. lia.
  - intro wide. pose proof Limits.normal_cost. pose proof Limits.eager_cost.
    assert (both:Family.together k 2 (eq normal_whnf_rounds)) by (apply two;lia).
    destruct both as (gs & size & widths & _ & ready).
    destruct (ready _ eq_refl) as (j & ds & hit).
    exists gs,j,ds,normal_whnf_rounds. split;[assumption|]. split;[assumption|].
    split;[assumption|]. intro b. apply (proj2 (@window _ _ _ _ b hit)). lia.
Qed.

Print Assumptions targets.
Print Assumptions minimum.
Print Assumptions five.
Print Assumptions two.
Print Assumptions window.
Print Assumptions six.
Print Assumptions sharp.
