(** Fix the public checking fuel at seven and the number of declarations
    at two. At each height all smaller batch budgets give identical
    answers for every word, despite opposite semantic observations. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker Declarations WhnfPolicy EagerPolicy.
From Joint Require Import Arrows LabelledProgram BottomView BottomSelf SeedTower AtomCost.
From Joint Require BottomCompare BottomInfer BottomCost.
From Front Require Import HeadScan HeadStep.
From Bridge Require Observe Chronology CostTable.
From Live Require Import Twins.
From Live Require Metadata Probe Suspend.
From Peel Require Refine Strip Diagonal.
From Zeta Require LetCases Padded Alias.
From Beta Require Batch.
From Total Require Complete.
From Relay Require Graph GraphRun Rewrite Segment Semantics Meter.
Import ListNotations.
Set Implicit Arguments.
Local Unset Lia Cache.

Definition hide x:=EApp (lam x) (EBVar 0).
Definition direct:=hide (EBVar 0).
Definition duplicate:=hide LetCases.twice.
Definition value h x:=lam (Graph.stack h b x).
Definition site h x:=env (value h x).

Lemma infer_stack h x : is_eager_reduce_argument x=false ->
  Alias.inside x=Accept (paint b) ->
  Alias.inside (Graph.stack h b x)=Accept (paint b).
Proof.
  intros ordinary ok.
  induction h as [|h ih];[exact ok|].
  apply (@Graph.one b [] 5 Alias.g _ 0).
  - destruct h;[exact ordinary|reflexivity].
  - apply Nat.le_0_l.
  - exact ih.
Qed.

Lemma public h x : Syntax.scoped 1 x=true -> is_eager_reduce_argument x=false ->
  Alias.inside x=Accept (paint b) -> accepted (value h x).
Proof.
  intros sc ordinary ok. apply Padded.accepted. split.
  - induction h;[exact sc|exact IHh].
  - change ((et <- (t <- Alias.inside (Graph.stack h b x) ;; Accept (EPi NameAnon BDefault (paint b) t)) ;;
           test <- defeq 7 [] [] empty_context et ty ;; require test TypeMismatch)=Accept tt).
    rewrite infer_stack by assumption. reflexivity.
Qed.

Theorem accepted_both h :
  accepted (value h direct) /\ accepted (value h duplicate).
Proof. split;apply public;reflexivity. Qed.

Lemma depth n h x : n<=h -> Segment.limit n (Graph.stack h b (hide x))=n.
Proof.
  induction n as [|n ih] in h|-*;[destruct h;reflexivity|].
  destruct h as [|h];intro le;[lia|].
  change (S (Segment.limit n (Graph.stack h b (hide x)))=S n). f_equal. apply ih. lia.
Qed.

Lemma canonical n x :
  Rewrite.guide (Segment.limit n) (env (lam x))=env (lam (Strip.bare (Segment.done n x))).
Proof. now destruct n. Qed.

Lemma under n h x : n<=h ->
  Strip.bare (Segment.done n (Graph.stack h b (hide x)))=Graph.stack (h-n) b (hide x).
Proof.
  intro le. unfold Segment.done. rewrite depth,GraphRun.steps,GraphRun.erase by exact le.
  now destruct (h-n).
Qed.

Lemma layer n h x w : n<=h ->
  Meter.probe n (site h (hide x)) w=Probe.run (site (h-n) (hide x)) w.
Proof.
  intro le. unfold site,value.
  change (Probe.run (Rewrite.guide (Segment.limit n) (env (lam (Graph.stack h b (hide x))))) w=
    Probe.run (env (lam (Graph.stack (h-n) b (hide x)))) w).
  now rewrite canonical,under.
Qed.

Lemma instructions h j i :
  read (site h direct) i=read (site j duplicate) i /\
  Suspend.peek (site h direct) i=Suspend.peek (site j duplicate) i.
Proof.
  unfold read,Suspend.peek,site,env. cbn [find_decl PrefixMatchAlias.entry exposed decl_name].
  destruct (name_eqb i c),(name_eqb i z),h,j;split;reflexivity.
Qed.

Lemma all_words h j w : Probe.run (site h direct) w=Probe.run (site j duplicate) w.
Proof.
  assert (plan:CostTable.table (site h direct)=CostTable.table (site j duplicate)) by
    (destruct h,j;reflexivity).
  unfold Probe.run. rewrite plan.
  destruct (CostTable.plan _ _) as [d [|i t]];[reflexivity|].
  unfold Probe.inspect,Observe.inspect,Probe.extra.
  now rewrite (proj1 (instructions h j i)),(proj2 (instructions h j i)).
Qed.

Theorem blind n h w : n<=h ->
  Meter.probe n (site h direct) w=Meter.probe n (site h duplicate) w.
Proof.
  intro le. unfold direct,duplicate. rewrite !layer by exact le. apply all_words.
Qed.

Lemma later h l x :
  Strip.bare (Segment.done (h+l) (Graph.stack h b x))=Strip.bare (Segment.done l x).
Proof.
  induction h;[reflexivity|]. cbn [Nat.add].
  change (Strip.bare (Segment.done (S (h+l)) (EApp (lam (EBVar 0)) (Graph.stack h b x)))=Strip.bare (Segment.done l x)).
  rewrite (@Segment.done_app (h+l) (lam (EBVar 0)) (Graph.stack h b x) (Graph.stack h b x) eq_refl).
  exact IHh.
Qed.

Lemma align h l x w :
  Meter.probe (h+l) (site h x) w=Meter.probe l (site 0 x) w.
Proof.
  unfold site,value.
  change (Probe.run (Rewrite.guide (Segment.limit (h+l)) (env (lam (Graph.stack h b x)))) w=
    Probe.run (Rewrite.guide (Segment.limit l) (env (lam x))) w).
  now rewrite !canonical,later.
Qed.

Definition pass:=Probe.Known Observe.Pass.
Definition pause:=Probe.Pause true (instantiate LetCases.twice (EBVar 0)) [].

Theorem strict h :
  Meter.probe h (site h direct) [c]=None /\
  Meter.probe h (site h duplicate) [c]=None /\
  Meter.probe (S h) (site h direct) [c]=Some pass /\
  Meter.probe (S h) (site h duplicate) [c]=Some pause.
Proof.
  replace h with (h+0) at 1 3 by lia. replace (S h) with (h+1) by lia.
  rewrite !align. exact Meter.split_pair.
Qed.

Lemma ordered h :
  Chronology.ordered (site h direct) /\ Chronology.ordered (site h duplicate).
Proof.
  destruct (accepted_both h) as [[d _] [u _]]. split;eapply Chronology.chronological;eassumption.
Qed.

Theorem answers n h :
  Meter.probe n (site h direct) [c]=(if h<?n then Some pass else None) /\
  Meter.probe n (site h duplicate) [c]=(if h<?n then Some pause else None).
Proof.
  destruct (strict h) as (x & y & p & q). destruct (ordered h) as [o v].
  destruct (Nat.ltb_spec h n) as [yes|no].
  - split;[exact (@Meter.monotone _ _ _ _ _ yes o p)|exact (@Meter.monotone _ _ _ _ _ yes v q)].
  - split.
    + destruct (Meter.probe n (site h direct) [c]) eqn:e;[|reflexivity].
      pose proof (@Meter.monotone _ _ _ _ _ no o e). congruence.
    + destruct (Meter.probe n (site h duplicate) [c]) eqn:e;[|reflexivity].
      pose proof (@Meter.monotone _ _ _ _ _ no v e). congruence.
Qed.

Theorem indistinguishable n h :
  (forall w,Meter.probe n (site h direct) w=Meter.probe n (site h duplicate) w) <-> n<=h.
Proof.
  split;[|intros le w;now apply blind].
  intro eq. specialize (eq [c]). destruct (answers n h) as [d u].
  rewrite d,u in eq. destruct (Nat.ltb_spec h n);[discriminate|assumption].
Qed.

Theorem split_sites h colour : (forall t,forget (colour t)=t) ->
  Observe.reflects (site h direct) [c] colour /\
  ~Observe.reflects (site h duplicate) [c] colour /\
  forall d,Arrows.scoped 0 d ->
    ~Diagonal.answers (site h direct) [c] colour d /\
     Diagonal.answers (site h duplicate) [c] colour d.
Proof.
  intros erase. destruct (strict h) as (_ & _ & x & y).
  destruct (accepted_both h) as [[d _] [u _]].
  destruct (@Semantics.admitted 7 _ _ _ _ _ colour d erase x) as [p q].
  destruct (@Semantics.admitted 7 _ _ _ _ _ colour u erase y) as [r s].
  split;[apply p;reflexivity|]. split.
  - intro eq. apply r in eq. discriminate.
  - intros j sc. rewrite q,s by exact sc. split;[intro ne;apply ne;reflexivity|discriminate].
Qed.

Theorem obstruction h colour : (forall t,forget (colour t)=t) ->
  exists v u,accepted v /\ accepted u /\
    (forall n,(forall w,Meter.probe n (env v) w=Meter.probe n (env u) w) <-> n<=h) /\
    Observe.reflects (env v) [c] colour /\ ~Observe.reflects (env u) [c] colour.
Proof.
  intro erase. destruct (@split_sites h colour erase) as [yes [no _]].
  exists (value h direct),(value h duplicate). destruct (accepted_both h) as [d u].
  split;[exact d|]. split;[exact u|].
  split;[intro n;apply indistinguishable|exact (conj yes no)].
Qed.

(** Allow different depths for the two bodies, even when the
    budget function is itself chosen after examining syntax. *)
Lemma bounded k h x w : k (Graph.stack h b (hide x))<=h ->
  Semantics.probe k (site h (hide x)) w=
  Probe.run (site (h-k (Graph.stack h b (hide x))) (hide x)) w.
Proof.
  intro le.
  assert (guide:forall y,Rewrite.guide k (env (lam y))=
      env (lam (Strip.bare (Batch.reduce (k y) y)))).
  { intro y. unfold Rewrite.guide,Rewrite.table,Strip.erase.
    cbn [env link lam PrefixMatchAlias.entry exposed map Rewrite.convert Rewrite.reduce Strip.strip row].
    unfold Rewrite.reduce. destruct (k (call z (EBVar 0)));reflexivity. }
  change (Probe.run (Rewrite.guide k (env (lam (Graph.stack h b (hide x))))) w=Probe.run (site (h-k (Graph.stack h b (hide x))) (hide x)) w).
  rewrite guide,GraphRun.steps,GraphRun.erase by exact le.
  now destruct (h-k (Graph.stack h b (hide x))).
Qed.

Theorem bounded_pair h k l w :
  k (Graph.stack h b direct)<=h -> l (Graph.stack h b duplicate)<=h ->
  Semantics.probe k (site h direct) w=Semantics.probe l (site h duplicate) w.
Proof.
  unfold direct,duplicate. intros left right.
  rewrite (@bounded k h _ w left),(@bounded l h _ w right). apply all_words.
Qed.

Print Assumptions infer_stack.
Print Assumptions public.
Print Assumptions accepted_both.
Print Assumptions depth.
Print Assumptions canonical.
Print Assumptions under.
Print Assumptions layer.
Print Assumptions instructions.
Print Assumptions all_words.
Print Assumptions blind.
Print Assumptions later.
Print Assumptions align.
Print Assumptions strict.
Print Assumptions ordered.
Print Assumptions answers.
Print Assumptions indistinguishable.
Print Assumptions split_sites.
Print Assumptions obstruction.
Print Assumptions bounded.
Print Assumptions bounded_pair.
