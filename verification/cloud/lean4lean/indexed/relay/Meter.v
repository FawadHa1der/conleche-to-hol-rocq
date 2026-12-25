(** Segment the budget by actual beta batches. One round of this
    analysis includes all lets and metadata before the next batch. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker Declarations WhnfPolicy.
From Joint Require Import Arrows LabelledProgram.
From Front Require Import HeadScan HeadStep.
From Bridge Require Chronology Observe.
From Live Require Probe Twins.
From Peel Require Refine Strip Diagonal.
From Zeta Require Sweep LetCases Oracle.
From Beta Require Batch.
From Total Require Complete.
From Relay Require Rewrite Plan Site Semantics Increase Segment.
Import ListNotations.
Set Implicit Arguments.
Local Unset Lia Cache.

Definition probe n:=Semantics.probe (Segment.limit n).
Definition table n:=Rewrite.table (Segment.limit n).

Theorem start env : table 0 env=Complete.table env.
Proof.
  unfold table,Complete.table,Rewrite.table,Sweep.table.
  apply map_ext_in. intros d here.
  assert (le:Complete.cost d<=Complete.budget env).
  { clear -here. induction env as [|a xs ih];[contradiction|].
    cbn [Complete.budget]. destruct here as [->|yes];[apply Nat.le_max_l|].
    eapply Nat.le_trans;[apply ih;assumption|apply Nat.le_max_r]. }
  destruct d as [i [|p ps] ty [x|] kind hint];try reflexivity.
  destruct x,kind;try reflexivity.
  cbn [Rewrite.convert Sweep.convert]. unfold Rewrite.reduce. now rewrite (@Segment.zero x2 (Complete.budget env) le).
Qed.

Lemma zero env w : probe 0 env w=Complete.probe env w.
Proof.
  change (Refine.run (table 0 env) w=Refine.run (Complete.table env) w).
  now rewrite start.
Qed.

Theorem monotone i j env w o : i<=j -> Chronology.ordered env ->
  probe i env w=Some o -> probe j env w=Some o.
Proof. intro le. apply Increase.monotone_budget. intro y. now apply Segment.monotone. Qed.

Theorem conservative i j env w o : Chronology.ordered env ->
  Oracle.probe i env w=Some o -> probe j env w=Some o.
Proof.
  intros ord old. apply (@monotone 0 j env w o (Nat.le_0_l _) ord).
  rewrite zero. apply Complete.any_probe;[assumption|now exists i].
Qed.

Theorem cover n env w o : Chronology.ordered env ->
  Semantics.probe (Rewrite.uniform n) env w=Some o -> probe n env w=Some o.
Proof.
  intro ord. apply Increase.monotone;[|assumption].
  intro y. unfold Rewrite.reduce,Rewrite.uniform.
  destruct (le_dec n (Segment.limit n y));[now left|]. right.
  rewrite <-(@Segment.no_cap n n y (Nat.le_refl _)),Segment.exact,Nat.min_r by lia.
  reflexivity.
Qed.

Fixpoint upper (k:Rewrite.budget) (env:environment) :=
  match env with
  | []=>0
  | d::ds=>Nat.max (match decl_value d with
      | Some (ELam _ _ _ y)=>k y | _=>0 end) (upper k ds)
  end.

Lemma same k env : Rewrite.table k env=Rewrite.table (fun y=>Nat.min (k y) (upper k env)) env.
Proof.
  unfold Rewrite.table. apply map_ext_in. intros d here.
  assert (le:(match decl_value d with Some (ELam _ _ _ y)=>k y | _=>0 end)<=upper k env).
  { clear -here. induction env as [|a xs ih];[contradiction|].
    cbn [upper]. destruct here as [->|yes];[apply Nat.le_max_l|].
    eapply Nat.le_trans;[apply ih;assumption|apply Nat.le_max_r]. }
  destruct d as [i [|p ps] ty [x|] kind hint];try reflexivity. destruct x,kind;try reflexivity.
  cbn [Rewrite.convert]. unfold Rewrite.reduce. rewrite Nat.min_l by exact le. reflexivity.
Qed.

Theorem cofinal env w o : Chronology.ordered env ->
  ((exists k,Semantics.probe k env w=Some o) <-> exists n,probe n env w=Some o).
Proof.
  intro ord. split;[|intros [n ok];now exists (Segment.limit n)].
  intros [k ok]. exists (upper k env). apply cover;[assumption|].
  unfold Semantics.probe in ok. rewrite same in ok.
  eapply Increase.monotone_budget;[|exact ord|exact ok]. intro y. apply Nat.le_min_r.
Qed.

Example split_pair :
  probe 0 (Twins.env Complete.direct) [Twins.c]=None /\
  probe 0 (Twins.env Complete.duplicate) [Twins.c]=None /\
  probe 1 (Twins.env Complete.direct) [Twins.c]=Some (Probe.Known Observe.Pass) /\
  probe 1 (Twins.env Complete.duplicate) [Twins.c]=
    Some (Probe.Pause true (instantiate LetCases.twice (EBVar 0)) []).
Proof. vm_compute. repeat split. Qed.

Theorem separated colour : (forall t,forget (colour t)=t) ->
  Observe.reflects (Twins.env Complete.direct) [Twins.c] colour /\
  ~Observe.reflects (Twins.env Complete.duplicate) [Twins.c] colour.
Proof.
  intros erase. destruct Complete.public as [[a _] [[b _] _]].
  destruct split_pair as (_ & _ & one & two).
  destruct (@Semantics.admitted _ _ _ _ _ _ colour a erase one) as [yes _].
  destruct (@Semantics.admitted _ _ _ _ _ _ colour b erase two) as [no _].
  split;[now apply yes|intro eq;apply no in eq;discriminate].
Qed.

Print Assumptions start.
Print Assumptions zero.
Print Assumptions monotone.
Print Assumptions conservative.
Print Assumptions cover.
Print Assumptions same.
Print Assumptions cofinal.
Print Assumptions split_pair.
Print Assumptions separated.
