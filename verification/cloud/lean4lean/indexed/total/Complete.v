(** A computable least bound for the whole transformed table.
    This is a saturation result for the bounded analyses. They may
    all remain inconclusive, or a particular site may finish earlier. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker Declarations.
From Joint Require Import Arrows LabelledProgram PrefixMatchStream.
From Bridge Require Chronology Observe.
From Live Require Probe.
From Peel Require Strip Diagonal.
From Zeta Require Sweep Refinement Oracle Reader.
From Total Require Grade.
From LeanPort Require Import WhnfPolicy EagerPolicy.
From Joint Require Import ArrowMachine ArrowReader WeakHead BottomView BottomSelf PrefixMatchAlias SeedTower.
From Joint Require Reduction Scott BottomRawInfer PolicyCore PolicyTrace PolicyImage.
From Front Require Import HeadScan HeadStep.
From Front Require HeadExact.
From Bridge Require CostTable.
From Live Require Import Twins.
From Live Require Suspend.
From Peel Require Refine.
From Zeta Require LetCases.
Import ListNotations.
Set Implicit Arguments.
Local Unset Lia Cache.

Definition cost d :=
  match d with
  | Build_declaration _ [] _ (Some (ELam _ _ _ y)) DDefinition _=>Grade.grade [] y
  | _=>0 end.

Fixpoint budget (ds:environment) :=
  match ds with
  | []=>0 | d::tail=>Nat.max (cost d) (budget tail) end.

Lemma row k d : cost d <= k <->
  (forall l, k<=l -> Sweep.convert l d=Sweep.convert k d).
Proof.
  destruct d as [i [|p ps] ty [x|] kind hint];try (split;[reflexivity|intros;apply Nat.le_0_l]).
  destruct x,kind;try (split;[reflexivity|intros;apply Nat.le_0_l]).
  cbn [cost Sweep.convert]. rewrite <-Grade.least. split.
  - intros ok l le. now rewrite (ok l le).
  - intros eq l le. specialize (eq l le). now injection eq.
Qed.

Theorem least k ds : budget ds<=k <->
  (forall l,k<=l -> Sweep.table l ds=Sweep.table k ds).
Proof.
  induction ds as [|d ds ih];[split;[reflexivity|intros;apply Nat.le_0_l]|].
  cbn [budget]. rewrite Nat.max_lub_iff,row,ih.
  match goal with |- ?L <-> _ => change (L <-> (forall l,k<=l -> Sweep.convert l d::Sweep.table l ds=
                                  Sweep.convert k d::Sweep.table k ds)) end.
  split.
  - intros [h g] l le. now rewrite (h l le),(g l le).
  - intro e. split;intros l le;specialize (e l le);now injection e.
Qed.

Definition table ds:=Sweep.table (budget ds) ds.
Definition probe ds:=Oracle.probe (budget ds) ds.
Definition reader ds:=Reader.reader (budget ds) ds.

Theorem fixed k ds : budget ds<=k -> Sweep.table k ds=table ds.
Proof. apply (proj1 (least _ _) (Nat.le_refl _)). Qed.

Theorem parsed k ds tr E : chunks ds ->
  (Reader.reader k ds tr E <-> budget ds<=k /\ reader ds tr E).
Proof.
  intro pieces. unfold reader. split.
  - intro hit. assert (le:budget ds<=k).
    { apply least. intros l bound. exact (proj1 (@Reader.stable k l ds tr E bound pieces hit)). }
    split;[exact le|]. unfold Reader.reader in *. now rewrite (@fixed k ds le) in hit.
  - intros [le hit]. exact (proj2 (@Reader.stable _ k ds tr E le pieces hit)).
Qed.

Corollary any_reader ds tr E : chunks ds ->
  (reader ds tr E <-> exists k, Reader.reader k ds tr E).
Proof.
  intros pieces. split;[intro h;exists (budget ds);exact h|].
  intros [k h]. exact (proj2 (proj1 (@parsed k ds tr E pieces) h)).
Qed.

Theorem any_probe ds w o : Chronology.ordered ds ->
  (probe ds w=Some o <-> exists k, Oracle.probe k ds w=Some o).
Proof.
  intro ord. split;[intro h;exists (budget ds);exact h|].
  intros [k hit]. destruct (le_dec k (budget ds)) as [le|gt].
  - exact (@Refinement.monotone k (budget ds) ds w o le ord hit).
  - unfold Oracle.probe in hit. now rewrite (@fixed k ds ltac:(lia)) in hit.
Qed.

Corollary unknown ds w : Chronology.ordered ds ->
  (probe ds w=None <-> forall k,Oracle.probe k ds w=None).
Proof.
  intro ord. split;[|intro h;apply h]. intros miss k.
  destruct (Oracle.probe k ds w) as [o|] eqn:hit;[|reflexivity].
  pose proof (proj2 (@any_probe ds w o ord) (ex_intro _ k hit)). congruence.
Qed.

Theorem admitted f rs ds w o colour :
  check_declarations f [] rs=Accept ds -> (forall t,forget (colour t)=t) ->
  probe ds w=Some o ->
  (Observe.reflects ds w colour <-> o=Probe.Known Observe.Pass) /\
  (forall d,Arrows.scoped 0 d ->
    (Diagonal.answers ds w colour d <-> o<>Probe.Known Observe.Pass)).
Proof. exact (@Oracle.admitted f rs ds (budget ds) w o colour). Qed.

Print Assumptions row.
Print Assumptions least.
Print Assumptions fixed.
Print Assumptions parsed.
Print Assumptions any_reader.
Print Assumptions any_probe.
Print Assumptions unknown.
Print Assumptions admitted.

(** A beta redex in place of the let defeats every depth.
    Conclusive answers of all probes still fail to distinguish
    these publicly accepted sites on every name sequence. *)
Import LetCases (steps, opening, small, enough, local_program, twice).
Definition hide y:=lam (EApp (lam y) (EBVar 0)).
Definition direct:=hide (EBVar 0).
Definition duplicate:=hide twice.

Example public : accepted direct /\ accepted duplicate /\
  check_defeq 12 [] [] empty_context direct duplicate=Accept tt.
Proof. vm_compute. repeat split. Qed.

Example opaque :
  Strip.erase (env direct)=env direct /\ Strip.erase (env duplicate)=env duplicate /\
  CostTable.table (env direct)=CostTable.table (env duplicate) /\
  probe (env direct) [c]=None /\ probe (env duplicate) [c]=None.
Proof. vm_compute. repeat split. Qed.

Lemma release mode g ps f m x : program g x ->
  steps mode direct g ps (S (S f)) (S m) (EApp direct x)=
    core (S f) (env direct) ps g x.
Proof.
  intro pg.
  assert (eq:whnf_core_step (checker_mode mode (S (S f)) (env direct) ps)
    (S (S f)) (env direct) ps false g (EApp direct x)=core (S f) (env direct) ps g x).
  { change (PolicyCore.local mode (S f) (env direct) ps g
        x=core (S f) (env direct) ps g x).
    now apply PolicyCore.stable. }
  unfold steps.
  destruct (@core_sound (env direct) ps g (S f) x pg) as [miss|(y & yes & _ & quiet)].
  - rewrite miss in eq |- *. apply run_whnf_rounds_decline.
    unfold step,whnf_round_step. now rewrite eq.
  - rewrite yes in eq |- *. pose proof (quiet_finish quiet eq) as ok.
    unfold step. cbn [run_whnf_rounds]. now rewrite ok.
Qed.

Lemma delay mode g ps f m x :
  steps mode duplicate g ps (S (S f)) (S m) (EApp duplicate x)=
    Accept (instantiate twice x).
Proof. reflexivity. Qed.

Theorem strict_method mode ps g f x : program g x ->
  whnf_method (checker_mode mode f (env direct) ps) g (call c x)=
    core (f-2) (env direct) ps g x.
Proof.
  intro pg. destruct f as [|[|[|f]]];[reflexivity|destruct mode;reflexivity| |].
  - rewrite small. reflexivity.
  - replace (S (S (S f))-2) with (S f) by lia.
    change (steps mode direct g ps (S (S f)) (whnf_round_limit mode) (call c x)=core (S f) (env direct) ps g x).
    destruct (enough mode) as [m len]. rewrite len,opening.
    now apply release.
Qed.

Theorem lazy_method mode ps g f x :
  whnf_method (checker_mode mode f (env duplicate) ps) g (call c x)=
    if 3<=?f then Accept (instantiate twice x) else Decline OutOfFuel.
Proof.
  destruct f as [|[|[|f]]];[reflexivity|destruct mode;reflexivity| |].
  - now apply small.
  - change (steps mode duplicate g ps (S (S f)) (whnf_round_limit mode) (call c x)=Accept (instantiate twice x)).
    destruct (enough mode) as [m len]. rewrite len,opening.
    apply delay.
Qed.

Theorem reflects colour : (forall t,forget (colour t)=t) ->
  Observe.reflects (env direct) [c] colour.
Proof.
  intros erase t sc. pose proof (@local_program colour t erase sc) as pg.
  pose proof (@PolicyTrace.reaches BottomWorld.bottom (colour t)) as reach.
  rewrite erase in reach. rewrite <-reach. unfold Observe.succeeds,whnf,checker.
  split.
  - intros ([|f] & y & hit);[discriminate|].
    rewrite HeadExact.supported,BottomRawInfer.support in hit.
    change (wrap [c] (body (colour t))) with (call c (body (colour t))) in hit.
    rewrite strict_method in hit by exact pg. exists y. exact (PolicyImage.sound pg hit).
  - intros (y & img). destruct (@PolicyImage.complete (env direct) [] empty_context _ _ pg img)
      as (f & _ & hit). exists (S (S f)),y. rewrite HeadExact.supported,BottomRawInfer.support.
    change (wrap [c] (body (colour t))) with (call c (body (colour t))).
    rewrite strict_method by exact pg. now replace (S (S f)-2) with f by lia.
Qed.

Theorem always colour : (forall t,forget (colour t)=t) ->
  forall t,Arrows.scoped 0 t -> Observe.succeeds (env duplicate) [c] colour t.
Proof.
  intros _ t _. exists 3,(instantiate twice (body (colour t))). unfold whnf,checker.
  rewrite HeadExact.supported,BottomRawInfer.support.
  change (wrap [c] (body (colour t))) with (call c (body (colour t))).
  rewrite lazy_method. reflexivity.
Qed.

Corollary fails colour : (forall t,forget (colour t)=t) ->
  ~Observe.reflects (env duplicate) [c] colour.
Proof.
  intros erase obs. apply Scott.omega_never.
  apply (proj1 (obs Reduction.omega ltac:(cbn;lia))). apply always;[exact erase|cbn;lia].
Qed.

Lemma instructions n :
  read (env direct) n=read (env duplicate) n /\
  Suspend.peek (env direct) n=Suspend.peek (env duplicate) n.
Proof.
  unfold read,Suspend.peek,env. cbn [find_decl entry exposed decl_name].
  destruct (name_eqb n c),(name_eqb n z);split;reflexivity.
Qed.

Theorem all_words w : Refine.run (env direct) w=Refine.run (env duplicate) w.
Proof.
  destruct opaque as (left & right & plan & _).
  unfold Refine.run,Probe.run. rewrite left,right,plan.
  destruct (CostTable.plan _ _) as [d [|n t]];[reflexivity|].
  unfold Probe.inspect,Observe.inspect,Probe.extra.
  now rewrite (proj1 (instructions n)),(proj2 (instructions n)).
Qed.


Theorem blind k w : Oracle.probe k (env direct) w=Oracle.probe k (env duplicate) w.
Proof.
  unfold Oracle.probe.
  rewrite (@fixed k (env direct) (Nat.le_0_l _)),(@fixed k (env duplicate) (Nat.le_0_l _)).
  apply all_words.
Qed.

Theorem counterexample colour : (forall t,forget (colour t)=t) ->
  exists v u,accepted v /\ accepted u /\
    check_defeq 12 [] [] empty_context v u=Accept tt /\
    (forall k w,Oracle.probe k (env v) w=Oracle.probe k (env u) w) /\
    Observe.reflects (env v) [c] colour /\ ~Observe.reflects (env u) [c] colour.
Proof.
  intro erase. destruct public as (av & au & eq). exists direct,duplicate.
  split;[exact av|]. split;[exact au|]. split;[assumption|]. split;[exact blind|].
  split;[now apply reflects|now apply fails].
Qed.

Print Assumptions public.
Print Assumptions opaque.
Print Assumptions release.
Print Assumptions delay.
Print Assumptions strict_method.
Print Assumptions lazy_method.
Print Assumptions reflects.
Print Assumptions always.
Print Assumptions fails.
Print Assumptions instructions.
Print Assumptions all_words.
Print Assumptions blind.
Print Assumptions counterexample.
