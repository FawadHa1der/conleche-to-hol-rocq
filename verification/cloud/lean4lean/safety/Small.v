(** Finite classification with a verified weak-head evaluator. A timeout
    never certifies divergence. The separate duplicator test supplies a
    positive invariant for every nonterminating input in this range. *)
From Stdlib Require Import List Arith Lia.
From LeanPort Require Import PatternConfluence.
From Joint Require Import Arrows Reduction WeakHead Observe Cost Enumerate Duplicators.
Import ListNotations Cost.Cost.
Set Implicit Arguments.
Unset Strict Implicit.

Local Abbreviation term := (tm unit).
Fixpoint next (t:term) : option term :=
  match t with
  | app f x =>
    match f with
    | lam _ b => Some (sub 0 x b)
    | _ => option_map (fun g => app g x) (next f)
    end
  | _ => None
  end.

Theorem next_exact t u : next t = Some u <-> wh_step t u.
Proof.
  split.
  - revert u. induction t as [i|[] b _|f ih x _]; intros u h; cbn [next] in h;
      try discriminate.
    destruct f as [i|[] b|a y]; try discriminate.
    + injection h as <-. apply wh_beta.
    + destruct (next (app a y)) as [g|] eqn:eq; try discriminate.
      injection h as <-. apply wh_app. now apply ih.
  - induction 1 as [b x|f g x h ih]; [reflexivity|].
    cbn [next]. rewrite ih. destruct f; [reflexivity|discriminate|reflexivity].
Qed.

Lemma next_none t : next t = None <-> forall u, ~ wh_step t u.
Proof.
  split; [intros h u s; apply next_exact in s; congruence|].
  intro nf. destruct (next t) eqn:e; [|reflexivity].
  exfalso. exact (nf _ (proj1 (next_exact _ _) e)).
Qed.

Fixpoint ticks (fuel:nat) t : option nat :=
  match next t with
  | None => Some 0
  | Some u =>
    match fuel with
    | 0 => None
    | S k => option_map S (ticks k u)
    end
  end.

Theorem ticks_sound fuel t n : ticks fuel t = Some n ->
  source_time t n /\ n <= fuel.
Proof.
  revert t n. induction fuel as [|k ih]; intros t n;
    cbn [ticks]; destruct (next t) as [u|] eqn:e; try discriminate;
    try solve [injection 1 as <-; split;
      [exists t; split; [constructor|now apply next_none]|lia]].
  destruct (ticks k u) as [m|] eqn:eq; try discriminate.
  injection 1 as <-. destruct (ih _ _ eq) as [[v [r nf]] le].
  split; [|lia]. exists v. exact (conj (tick (proj1 (next_exact _ _) e) r) nf).
Qed.

Theorem ticks_exact fuel t n :
  ticks fuel t = Some n <-> source_time t n /\ n <= fuel.
Proof.
  split; [apply ticks_sound|].
  intros [[u [r nf]] le]. revert fuel le.
  induction r as [x|k x y z step _ ih]; intros [|fuel] le; try lia; cbn [ticks].
  - now rewrite (proj2 (next_none _) nf).
  - now rewrite (proj2 (next_none _) nf).
  - rewrite (proj2 (next_exact _ _) step), (ih nf fuel ltac:(lia)). reflexivity.
Qed.

Definition inputs n := flat_map (fun i => terms i 0) (seq 0 (S n)).

Theorem inputs_spec n t : In t (inputs n) <-> Arrows.scoped 0 t /\ nodes t <= n.
Proof.
  unfold inputs. rewrite in_flat_map. split.
  - intros [i [r h]]. apply in_seq in r. apply terms_spec in h. intuition lia.
  - intros [sc le]. exists (nodes t). rewrite in_seq, terms_spec. intuition lia.
Qed.

Lemma inputs_nodup n : NoDup (inputs n).
Proof.
  apply ExactSize.nodup_flat; [apply seq_NoDup|intros; apply terms_nodup|].
  intros i j t _ _ hi hj. apply terms_spec in hi. apply terms_spec in hj. destruct hi, hj. congruence.
Qed.

Definition resolved t :=
  if perpetual t then true else
    match ticks 4 t with Some _ => true | None => false end.

Definition exceptions := [omega; app dup triple_right; app dup triple_left;
  app triple_right dup; app triple_left dup].

Example checked_range : forallb resolved (inputs 11) = true.
Proof. vm_compute. reflexivity. Qed.

Example exception_list : filter perpetual (inputs 11) = exceptions.
Proof. vm_compute. reflexivity. Qed.

Theorem small_classification t :
  Arrows.scoped 0 t -> nodes t <= 11 ->
  (In t exceptions /\ ~ wh_halts t) \/
  (~ In t exceptions /\ exists n, source_time t n /\ n <= 4).
Proof.
  intros sc sz. pose proof (proj2 (inputs_spec _ _) (conj sc sz)) as member.
  pose proof (proj1 (forallb_forall _ _) checked_range _ member) as ok.
  rewrite <- exception_list, filter_In. unfold resolved in ok.
  destruct (perpetual t) eqn:cycle.
  - left. split; [tauto|now apply perpetual_sound].
  - right. split; [intros [_ h]; discriminate|].
    destruct (ticks 4 t) as [n|] eqn:time; try discriminate.
    exists n. exact (ticks_sound time).
Qed.

Theorem small_iff t : Arrows.scoped 0 t -> nodes t <= 11 ->
  (wh_halts t <-> ~ In t exceptions).
Proof.
  intros sc sz. destruct (small_classification sc sz) as [[e h]|[e [n [[u [r nf]] _]]]].
  - tauto.
  - split; [tauto|]. intro. exists u. exact (conj (forget r) nf).
Qed.

Example sharp_four :
  exists t, Arrows.scoped 0 t /\ nodes t = 10 /\ source_time t 4.
Proof.
  exists (app dup (lam tt (app (var 0) identity))).
  split; [cbn; lia|]. split; [reflexivity|].
  exact (proj1 (@ticks_sound 4 (app dup (lam tt (app (var 0) identity))) 4 eq_refl)).
Qed.

Print Assumptions next_exact.
Print Assumptions next_none.
Print Assumptions ticks_sound.
Print Assumptions ticks_exact.
Print Assumptions inputs_spec.
Print Assumptions inputs_nodup.
Print Assumptions checked_range.
Print Assumptions exception_list.
Print Assumptions small_classification.
Print Assumptions small_iff.
Print Assumptions sharp_four.
