(** Use binary counts on an admitted table, rather than materializing
    a potentially exponential expansion trace. *)
From Stdlib Require Import List Bool Arith NArith Lia.
From LeanPort Require Import Syntax Checker Declarations EagerPolicy WhnfPolicy.
From Joint Require Import Arrows WeakHead LabelledProgram ArrowReader ArrowMachine
  BottomView PrefixMatchAlias SeedTower ComposeData PickTable NeutralRead NeutralCost.
From Front Require Import HeadScan HeadDecide.
From Bridge Require Import Observe.
From Bridge Require CostTable Agreement Admitted Chronology.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Unset Lia Cache.

Definition outcome env (cost:CostTable.cost) :=
  let '(d,r):=cost in inspect env (N.ltb d 100000%N) r.
Definition run env w := outcome env (CostTable.plan (CostTable.table env) w).
Lemma budget d :
  N.ltb (N.of_nat d) 100000%N = (d<?normal_whnf_rounds).
Proof.
  assert (eq:N.of_nat normal_whnf_rounds=100000%N) by (vm_compute;reflexivity).
  rewrite <-eq. generalize normal_whnf_rounds. intro n.
  destruct (N.ltb_spec (N.of_nat d) (N.of_nat n)),(Nat.ltb_spec d n);try reflexivity;lia.
Qed.
Theorem exact env w : Chronology.ordered env -> run env w=classify env w.
Proof.
  intro ord. destruct (@CostTable.realize env w ord) as (ds & r & hit & price).
  unfold run,classify. rewrite hit,price. cbn [outcome]. now rewrite budget.
Qed.
Theorem common ns a env xs w d r :
  Chronology.ordered env -> NeutralRead.accept ns a env=Some xs -> below (length xs) w ->
  plan (costs xs) w=(d,r) ->
  CostTable.plan (CostTable.table env) (Agreement.spell ns w)=
    (N.of_nat d,Agreement.spell ns r).
Proof.
  intros ord ok small price. destruct (@Agreement.agreement ns a env xs w d r ok small price)
    as [(ds & len & hit) _]. rewrite (@CostTable.exact env _ _ _ ord hit),len. reflexivity.
Qed.

Theorem public f rs env w colour : check_declarations f [] rs=Accept env ->
  (forall t,forget (colour t)=t) ->
  (run env w=Some Pass <-> run env w<>None /\ reflects env w colour).
Proof.
  intros ok erase. rewrite exact by exact (@Chronology.chronological f rs env ok).
  exact (@Observe.exact env w colour erase).
Qed.

Theorem probes f rs env w colour obs : check_declarations f [] rs=Accept env ->
  (forall t,forget (colour t)=t) -> run env w=Some obs ->
  (reflects env w colour <-> separates env w colour) /\
  (separates env w colour <-> obs=Pass).
Proof.
  intros ok erase. rewrite exact by exact (@Chronology.chronological f rs env ok).
  exact (@Observe.probes env w colour erase obs).
Qed.

Theorem check_and_extend f rs env w k ps g x ty :
  check_declarations f [] rs=Accept env ->
  check k env ps g (wrap w x) ty=Accept tt ->
  forall h more out,check_declarations h env more=Accept out ->
  CostTable.plan (CostTable.table out) w=CostTable.plan (CostTable.table env) w /\
  run out w=run env w.
Proof.
  intros batch typed h more out ok.
  pose proof (@Chronology.chronological f rs env batch) as ord.
  pose proof (@Chronology.extend h env more out ok ord) as ext.
  destruct (@Admitted.checked_call f rs env w k ps g x ty batch typed)
    as (ds & r & hit & _ & seen & stable).
  destruct (stable h more out ok) as [next _].
  assert (same:CostTable.plan (CostTable.table out) w=CostTable.plan (CostTable.table env) w).
  { rewrite (@CostTable.exact env w ds r ord hit),(@CostTable.exact out w ds r ext next).
    reflexivity. }
  split;[exact same|]. unfold run. rewrite same,(@CostTable.exact env w ds r ord hit).
  unfold outcome,inspect. destruct (N.ltb _ _);[|reflexivity].
  destruct r as [|n t];[reflexivity|].
  rewrite (@Admitted.keep h env more out ok n);[reflexivity|]. apply seen.
  apply in_or_app. right. now left.
Qed.

Example large : run CostTable.Test.env CostTable.Test.query=Some Fail.
Proof. vm_compute. reflexivity. Qed.

Print Assumptions budget.
Print Assumptions exact.
Print Assumptions common.
Print Assumptions public.
Print Assumptions probes.
Print Assumptions check_and_extend.
Print Assumptions large.
