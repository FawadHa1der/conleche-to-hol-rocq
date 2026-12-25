(** There is no fixed amount of head analysis sufficient even at
    two public declarations and checking fuel seven. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker Declarations WhnfPolicy EagerPolicy.
From Joint Require Import Arrows LabelledProgram BottomView BottomSelf SeedTower.
From Joint Require Scott Reduction.
From Front Require Import HeadScan HeadStep.
From Bridge Require Observe Chronology.
From Live Require Import Twins.
From Live Require Metadata Probe.
From Peel Require Refine Strip Diagonal.
From Zeta Require Sweep Oracle Refinement LetCases Padded.
Import ListNotations.
Set Implicit Arguments.
Local Unset Lia Cache.

Definition left_body:=LetCases.lets (EBVar 0) (EBVar 1).
Definition right_body:=LetCases.lets (EBVar 0) LetCases.twice.
Definition padded k x:=env (lam (Metadata.layers k x)).
Definition plain_site k:=padded k left_body.
Definition double_site k:=padded k right_body.

Lemma under k l x :
  Strip.bare (Sweep.reduce (k+l) (Metadata.layers k x))=Strip.bare (Sweep.reduce l x).
Proof. induction k;[reflexivity|exact IHk]. Qed.

Lemma canonical l x : Sweep.guide l (env (lam x))=env (lam (Strip.bare (Sweep.reduce l x))).
Proof. now destruct l. Qed.

Lemma guide k l x : Sweep.guide (k+l) (padded k x)=Sweep.guide l (padded 0 x).
Proof.
  unfold padded. rewrite !canonical.
  now rewrite under.
Qed.

Lemma layer k l x w :
  Oracle.probe (k+l) (padded k x) w=Oracle.probe l (padded 0 x) w.
Proof.
  change (Probe.run (Sweep.guide (k+l) (padded k x)) w=Probe.run (Sweep.guide l (padded 0 x)) w).
  now rewrite guide.
Qed.

Theorem blind k w : Oracle.probe k (plain_site k) w=Oracle.probe k (double_site k) w.
Proof.
  unfold plain_site,double_site. replace k with (k+0) at 1 3 by lia.
  rewrite !layer. exact (LetCases.all_words w).
Qed.

Definition pause:=Probe.Pause true (instantiate LetCases.twice (EBVar 0)) [].

Theorem strict k :
  Oracle.probe k (plain_site k) [c]=None /\ Oracle.probe k (double_site k) [c]=None /\
  Oracle.probe (S k) (plain_site k) [c]=Some (Probe.Known Observe.Pass) /\
  Oracle.probe (S k) (double_site k) [c]=Some pause.
Proof.
  assert (old:Oracle.probe k (plain_site k) [c]=None).
  { unfold plain_site. replace k with (k+0) at 1 by lia. rewrite layer. vm_compute. reflexivity. }
  split;[exact old|]. split;[now rewrite <-blind|].
  unfold plain_site,double_site. replace (S k) with (k+1) by lia.
  rewrite !layer. vm_compute. split;reflexivity.
Qed.

Theorem split_sites k colour : (forall t,forget (colour t)=t) ->
  Observe.reflects (plain_site k) [c] colour /\
  ~Observe.reflects (double_site k) [c] colour /\
  forall d,Arrows.scoped 0 d ->
    ~Diagonal.answers (plain_site k) [c] colour d /\
     Diagonal.answers (double_site k) [c] colour d.
Proof.
  intros erase. destruct (strict k) as (_ & _ & x & y).
  destruct (@Oracle.admitted 7 _ _ _ _ _ colour (proj1 (Padded.plain k)) erase x) as [p q].
  destruct (@Oracle.admitted 7 _ _ _ _ _ colour (proj1 (Padded.twice k)) erase y) as [r s].
  split;[apply p;reflexivity|]. split.
  - intro eq. apply r in eq. discriminate.
  - intros d sc. rewrite q,s by exact sc. split;[intro ne;apply ne;reflexivity|discriminate].
Qed.

Theorem obstruction k colour : (forall t,forget (colour t)=t) ->
  exists v u,accepted v /\ accepted u /\
    (forall w,Oracle.probe k (env v) w=Oracle.probe k (env u) w) /\
    Observe.reflects (env v) [c] colour /\ ~Observe.reflects (env u) [c] colour.
Proof.
  intros erase. destruct (@split_sites k colour erase) as [yes [no _]].
  exists (lam (Metadata.layers k left_body)),(lam (Metadata.layers k right_body)).
  split;[apply Padded.plain|]. split;[apply Padded.twice|].
  split;[apply blind|exact (conj yes no)].
Qed.

Print Assumptions under.
Print Assumptions canonical.
Print Assumptions guide.
Print Assumptions layer.
Print Assumptions blind.
Print Assumptions strict.
Print Assumptions split_sites.
Print Assumptions obstruction.
