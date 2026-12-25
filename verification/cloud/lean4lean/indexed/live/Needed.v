(** Every finite chronological prefix has an exact, duplicate-free
    circuit of singleton costs. Nonforwarders all use the zero
    input. Each forwarder charges one plus just the calls reached
    before the first nonempty residual, including that final call. *)
From Stdlib Require Import List Arith NArith Lia.
From LeanPort Require Import Syntax Declarations.
From Front Require Import HeadScan HeadDecide.
From Bridge Require Import CostTable.
From Bridge Require Chronology Double.
From Count Require Necessary.
From Live Require Import Gates.
Import ListNotations.
Set Implicit Arguments.
Local Unset Lia Cache.

Definition price ds n := N.to_nat (fst (lookup ds n)).

Fixpoint visited ds (w:list name) :=
  match w with
  | []=>[]
  | x::v=>x::match snd (lookup ds x) with
             | []=>visited ds v
             | _::_=>[]
             end
  end.

Lemma initial_segment ds w :
  exists u,w=visited ds w++u.
Proof.
  induction w as [|x v [u eq]];[now exists []|].
  cbn [visited]. destruct (snd _);[exists u;now cbn [app];rewrite <-eq|now exists v].
Qed.

Lemma charge_visited ds w :
  N.to_nat (fst (plan ds w))=total (map (price ds) (visited ds w)).
Proof.
  induction w as [|x v ih];[reflexivity|].
  unfold total,price in *. cbn [plan visited map fold_right].
  destruct (lookup ds x) as [c [|y t]];cbn [fst snd map fold_right].
  - destruct (plan ds v). cbn [fst] in *. now rewrite N2Nat.inj_add,ih.
  - now rewrite Nat.add_0_r.
Qed.

Definition covers env i t :=
  forall x,Chronology.stamp env x<=i -> In (price (table env) x) t.
Definition justified env i (t:list nat) :=
  forall d,In d t -> d=0 \/ exists x,Chronology.stamp env x<=i /\ price (table env) x=d.

Lemma base env : Chronology.ordered env -> covers env 0 [0].
Proof.
  intros ord x bound. pose proof (@Necessary.empty env ord x bound) as hit.
  unfold Necessary.weight in hit. destruct hit as [eq|[]]. left. unfold price. now injection eq.
Qed.

Lemma zero k t : circuit k t -> In 0 t.
Proof. induction 1;[now left|now right]. Qed.

Lemma add env k i t y : Chronology.ordered env -> Double.arity env k ->
  circuit k t -> covers env i t -> Chronology.stamp env y=S i ->
  ~In (price (table env) y) t -> circuit k (price (table env) y::t).
Proof.
  intros ord width prev seen stage new.
  assert (eq:price (table env) y=N.to_nat (fst (charge (table env) y (read env y)))).
  { unfold price. now rewrite (first env y (decreases ord y)). }
  destruct (read env y) as [[| |u]|] eqn:get.
  1,2,4: exfalso;apply new;rewrite eq;exact (zero prev).
  rewrite eq. cbn [charge bump fst]. rewrite N2Nat.inj_succ,charge_visited.
  destruct (initial_segment (table env) u) as [tail part].
  apply gate;[assumption| |].
  - rewrite length_map. specialize (width y u get).
    rewrite part,length_app in width. lia.
  - intros d member. apply in_map_iff in member as (x & <- & hit). apply seen.
    assert (old:In x u) by (rewrite part;apply in_or_app;now left).
    pose proof (@decreases env ord y u get x old). lia.
Qed.

Theorem prefix env k : Chronology.ordered env -> Double.arity env k ->
  forall i,exists t,circuit k t /\ NoDup t /\ length t<=S i /\
    covers env i t /\ justified env i t.
Proof.
  intros ord width. induction i as [|i (t & prev & unique & size & seen & sound)].
  - exists [0]. split;[constructor|]. split;[repeat constructor;cbn;tauto|].
    split;[reflexivity|]. split;[now apply base|]. intros d [<-|[]]. now left.
  - assert (older:justified env (S i) t).
    { intros d member. destruct (sound d member) as [eq|(x & le & hit)].
      - now left.
      - right. exists x. split;[lia|assumption]. }
    destruct (Necessary.owner env i) as [y at_stage].
    destruct (Nat.eq_dec (Chronology.stamp env y) (S i)) as [stage|skip].
    + destruct (in_dec Nat.eq_dec (price (table env) y) t) as [old|new].
      * exists t. split;[assumption|]. split;[assumption|]. split;[lia|]. split;[|assumption].
        intros x bound. destruct (Nat.eq_dec (Chronology.stamp env x) (S i)) as [eq|ne].
        -- now rewrite (at_stage _ eq).
        -- apply seen. lia.
      * exists (price (table env) y::t). split.
        -- exact (@add env k i t y ord width prev seen stage new).
        -- split;[now constructor|]. split;[cbn [length];lia|]. split.
           ++ intros x bound. destruct (Nat.eq_dec (Chronology.stamp env x) (S i)) as [eq|ne].
              ** rewrite (at_stage _ eq). now left.
              ** right. apply seen. lia.
           ++ intros d [<-|hit];[right;exists y;split;[lia|reflexivity]|now apply older].
    + exists t. split;[assumption|]. split;[assumption|]. split;[lia|]. split;[|assumption].
      intros x bound. apply seen. destruct (Nat.eq_dec (Chronology.stamp env x) (S i)) as [eq|ne].
      * rewrite (at_stage _ eq) in eq. contradiction.
      * lia.
Qed.

Lemma spelled env x ds r : Chronology.ordered env ->
  decide env [x]=Some (ds,r) -> price (table env) x=length ds.
Proof.
  intros ord hit. pose proof (@Necessary.spelled env x ds r ord hit) as eq.
  unfold Necessary.weight in eq. now injection eq.
Qed.

Theorem exact_prefix env k i : Chronology.ordered env -> Double.arity env k ->
  exists t,circuit k t /\ NoDup t /\ length t<=S i /\
    forall d,In d t <-> d=0 \/ exists x ds r,Chronology.stamp env x<=i /\
      decide env [x]=Some (ds,r) /\ length ds=d.
Proof.
  intros ord width. destruct (@prefix env k ord width i)
    as (t & valid & unique & size & seen & sound).
  exists t. split;[assumption|]. split;[assumption|]. split;[assumption|].
  intro d. split.
  - intro member. destruct (sound _ member) as [eq|(x & before & price')];[now left|].
    destruct (@CostTable.realize env [x] ord) as (ds & r & hit & _).
    right. exists x,ds,r. split;[assumption|]. split;[assumption|].
    now rewrite <-(@spelled env x ds r ord hit).
  - intros [->|(x & ds & r & before & hit & <-)];[exact (zero valid)|].
    rewrite <-(@spelled env x ds r ord hit). now apply seen.
Qed.

Theorem necessary env k : Chronology.ordered env -> Double.arity env k ->
  exists t,circuit k t /\ length t<=S (length env) /\
    forall x ds r,decide env [x]=Some (ds,r) -> In (length ds) t.
Proof.
  intros ord width. destruct (@prefix env k ord width (length env))
    as (t & valid & _ & size & seen & _).
  exists t. split;[assumption|]. split;[assumption|].
  intros x ds r hit. rewrite <-(@spelled env x ds r ord hit).
  apply seen. apply Chronology.range.
Qed.

Print Assumptions initial_segment.
Print Assumptions charge_visited.
Print Assumptions base.
Print Assumptions zero.
Print Assumptions add.
Print Assumptions prefix.
Print Assumptions spelled.
Print Assumptions exact_prefix.
Print Assumptions necessary.
