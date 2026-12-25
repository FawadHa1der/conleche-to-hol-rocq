(** Pure let stacks separate every depth, without input metadata. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker Declarations WhnfPolicy EagerPolicy.
From Joint Require Import Arrows LabelledProgram BottomView BottomSelf SeedTower.
From Joint Require Scott Reduction.
From Front Require Import HeadScan HeadStep.
From Bridge Require Observe Chronology.
From Live Require Import Twins.
From Live Require Metadata Probe.
From Peel Require Refine Strip Diagonal.
From Zeta Require Sweep Oracle Refinement LetCases Padded Hierarchy.
Import ListNotations.
Set Implicit Arguments.
Local Unset Lia Cache.

Import Hierarchy (left_body, right_body, canonical).

Fixpoint stack k x:=match k with
| 0=>x | S n=>LetCases.lets (stack n x) (EBVar 0)
end.
Definition g:=push_binding empty_context (paint b) None.
Definition inside y:=infer_step (checker 6 [] []) 6 [] [] true g y.

Lemma stack_type k x : inside x=Accept (paint b) -> inside (stack k x)=Accept (paint b).
Proof.
  intro ok. induction k;[exact ok|].
  change ((_ <- (t <- inside (stack k x) ;;
                 test <- defeq_method (checker 6 [] []) g t (paint b) ;;
                 require test TypeMismatch) ;; Accept (paint b))=Accept (paint b)).
  rewrite IHk. reflexivity.
Qed.

Lemma public k x : Syntax.scoped 1 x=true -> inside x=Accept (paint b) ->
  accepted (lam (stack k x)).
Proof.
  intros sc ok. apply Padded.accepted. split.
  - induction k;[exact sc|cbn [stack LetCases.lets Syntax.scoped];rewrite IHk;reflexivity].
  - change ((et <- (t <- inside (stack k x) ;; Accept (EPi NameAnon BDefault (paint b) t)) ;;
           test <- defeq 7 [] [] empty_context et ty ;; require test TypeMismatch)=Accept tt).
    rewrite stack_type by exact ok. reflexivity.
Qed.

Theorem plain k : accepted (lam (stack k left_body)).
Proof. apply public;reflexivity. Qed.
Theorem twice k : accepted (lam (stack k right_body)).
Proof. apply public;reflexivity. Qed.

Print Assumptions stack_type.
Print Assumptions public.
Print Assumptions plain.
Print Assumptions twice.
Definition wrapped k x:=env (lam (stack k x)).
Definition plain_site k:=wrapped k left_body.
Definition double_site k:=wrapped k right_body.

Lemma under k l x :
  Strip.bare (Sweep.reduce (k+l) (stack k x))=Strip.bare (Sweep.reduce l x).
Proof. induction k;[reflexivity|exact IHk]. Qed.


Lemma guide k l x : Sweep.guide (k+l) (wrapped k x)=Sweep.guide l (wrapped 0 x).
Proof.
  unfold wrapped. rewrite !canonical.
  now rewrite under.
Qed.

Lemma layer k l x w :
  Oracle.probe (k+l) (wrapped k x) w=Oracle.probe l (wrapped 0 x) w.
Proof.
  change (Probe.run (Sweep.guide (k+l) (wrapped k x)) w=Probe.run (Sweep.guide l (wrapped 0 x)) w).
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
  destruct (@Oracle.admitted 7 _ _ _ _ _ colour (proj1 (plain k)) erase x) as [p q].
  destruct (@Oracle.admitted 7 _ _ _ _ _ colour (proj1 (twice k)) erase y) as [r s].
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
  exists (lam (stack k left_body)),(lam (stack k right_body)).
  split;[apply plain|]. split;[apply twice|].
  split;[apply blind|exact (conj yes no)].
Qed.

Print Assumptions under.
Print Assumptions guide.
Print Assumptions layer.
Print Assumptions blind.
Print Assumptions strict.
Print Assumptions split_sites.
Print Assumptions obstruction.
