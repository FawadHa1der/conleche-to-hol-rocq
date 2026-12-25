(** A single addition circuit witnesses all singleton costs in an
    ordered table. A register stores one more than the expansion
    count, so an empty forwarding body costs one gate, 1+1. *)
From Stdlib Require Import List Arith NArith Lia.
From LeanPort Require Import Syntax Declarations.
From Front Require Import HeadScan HeadDecide.
From Bridge Require Import CostTable.
From Bridge Require Chronology Double Rigid.
From Count Require Import Chain.
Import ListNotations.
Set Implicit Arguments.
Local Unset Lia Cache.

Definition weight ds n := S (N.to_nat (fst (lookup ds n))).

Lemma unit_register t : chain t -> In 1 t.
Proof. induction 1;[now left|now right]. Qed.

(** A unary call, or a binary call whose first child stops,
    uses the unit register as the second summand. In particular
    the second child must not be charged when it is hidden. *)
Lemma gate ds t w : length w<=2 -> In 1 t ->
  (forall x,In x w -> In (weight ds x) t) ->
  exists p q,In p t /\ In q t /\
    S (N.to_nat (N.succ (fst (plan ds w))))=p+q.
Proof.
  intros len one old. destruct w as [|x [|y tail]].
  - exists 1,1. auto.
  - exists (weight ds x),1. split;[apply old;now left|]. split;[assumption|].
    rewrite Rigid.single,N2Nat.inj_succ. unfold weight. lia.
  - destruct tail;[|cbn [length] in len;lia].
    pose proof (old x (or_introl eq_refl)) as hz.
    pose proof (old y (or_intror (or_introl eq_refl))) as hy.
    rewrite N2Nat.inj_succ.
    change [x;y] with ([x]++[y]). rewrite CostTable.append,!Rigid.single.
    unfold weight in hz,hy. destruct (lookup ds x) as [a [|j t']].
    + destruct (lookup ds y) as [b r]. cbn [fst] in *.
      exists (S (N.to_nat a)),(S (N.to_nat b)). repeat split;try assumption.
      rewrite N2Nat.inj_add. lia.
    + cbn [fst] in *. exists (S (N.to_nat a)),1. repeat split;try assumption;lia.
Qed.

(** Even with shadowing, at most one name has any positive
    chronological stamp. Empty stages need no extra register. *)
Lemma owner env i : exists y,forall x,Chronology.stamp env x=S i -> x=y.
Proof.
  induction env as [|d env [y ih]].
  - exists NameAnon. intros x bad. discriminate.
  - destruct (Nat.eq_dec i (length env)) as [->|ne].
    + exists (decl_name d). intros x. cbn [Chronology.stamp].
      destruct (name_eqb x (decl_name d)) eqn:e;[intros;now apply name_eqb_eq|].
      pose proof (Chronology.range env x). lia.
    + exists y. intros x. cbn [Chronology.stamp].
      destruct (name_eqb x (decl_name d));[lia|apply ih].
Qed.

Definition covers env i t :=
  forall x,Chronology.stamp env x<=i -> In (weight (table env) x) t.

Lemma empty env : Chronology.ordered env -> covers env 0 [1].
Proof.
  intros ord x small. assert (none:find_decl x env=None).
  { destruct (find_decl x env) as [d|] eqn:hit;[|reflexivity].
    assert (p:Chronology.present env x) by (unfold Chronology.present;congruence).
    apply Chronology.positive in p. lia. }
  unfold weight. rewrite (first env x (decreases ord x)).
  unfold read. rewrite none. now left.
Qed.

Lemma add env i t y : Chronology.ordered env -> Double.arity env 2 ->
  chain t -> covers env i t -> Chronology.stamp env y=S i ->
  ~In (weight (table env) y) t -> chain (weight (table env) y::t).
Proof.
  intros ord width prev seen stage new. pose proof (unit_register prev) as one.
  assert (eq:weight (table env) y=
      S (N.to_nat (fst (charge (table env) y (read env y))))).
  { unfold weight. now rewrite (first env y (decreases ord y)). }
  destruct (read env y) as [[| |u]|] eqn:get.
  1,2,4: exfalso;apply new;rewrite eq;exact one.
  assert (old:forall x,In x u -> In (weight (table env) x) t).
  { intros x m. apply seen. pose proof (@decreases env ord y u get x m). lia. }
  destruct (@gate _ _ u (width y u get) one old) as (p & q & a & b & sum).
  rewrite eq. cbn [charge bump fst]. rewrite sum. now apply next.
Qed.

Theorem prefix env : Chronology.ordered env -> Double.arity env 2 ->
  forall i,exists t,chain t /\ NoDup t /\ length t<=S i /\ covers env i t.
Proof.
  intros ord width. induction i as [|i (t & prev & unique & small & seen)].
  - exists [1]. split;[constructor|]. split;[repeat constructor;cbn;tauto|].
    split;[reflexivity|now apply empty].
  - destruct (owner env i) as [y at_stage].
    destruct (Nat.eq_dec (Chronology.stamp env y) (S i)) as [stage|skip].
    + destruct (in_dec Nat.eq_dec (weight (table env) y) t) as [old|new].
      * exists t. split;[assumption|]. split;[assumption|]. split;[lia|].
        intros x bound. destruct (Nat.eq_dec (Chronology.stamp env x) (S i)) as [eq|ne].
        -- now rewrite (at_stage _ eq).
        -- apply seen. lia.
      * exists (weight (table env) y::t). split.
        -- exact (@add env i t y ord width prev seen stage new).
        -- split;[now constructor|]. split;[cbn [length];lia|].
           intros x bound. destruct (Nat.eq_dec (Chronology.stamp env x) (S i)) as [eq|ne].
           ++ rewrite (at_stage _ eq). now left.
           ++ right. apply seen. lia.
    + exists t. split;[assumption|]. split;[assumption|]. split;[lia|].
      intros x bound. apply seen. destruct (Nat.eq_dec (Chronology.stamp env x) (S i)) as [eq|ne].
      * rewrite (at_stage _ eq) in eq. contradiction.
      * lia.
Qed.

Lemma spelled env x ds r : Chronology.ordered env ->
  decide env [x]=Some (ds,r) -> weight (table env) x=S (length ds).
Proof.
  intros ord hit. unfold weight.
  rewrite <-Rigid.single,(@CostTable.exact env [x] ds r ord hit). cbn [fst].
  now rewrite Nat2N.id.
Qed.

Theorem simultaneous env : Chronology.ordered env -> Double.arity env 2 ->
  exists t,chain t /\ NoDup t /\ length t<=S (length env) /\
    forall x ds r,decide env [x]=Some (ds,r) -> In (S (length ds)) t.
Proof.
  intros ord width. destruct (@prefix env ord width (length env))
    as (t & valid & unique & small & seen).
  exists t. split;[assumption|]. split;[assumption|]. split;[assumption|].
  intros x ds r hit. rewrite <-(@spelled env x ds r ord hit).
  apply seen. apply Chronology.range.
Qed.

Theorem local_bound env x ds r : Chronology.ordered env -> Double.arity env 2 ->
  decide env [x]=Some (ds,r) -> fits (Chronology.stamp env x) (length ds).
Proof.
  intros ord width hit.
  destruct (@prefix env ord width (Chronology.stamp env x)) as (t & valid & _ & small & seen).
  exists t. split;[assumption|]. split;[assumption|].
  rewrite <-(@spelled env x ds r ord hit). apply seen. reflexivity.
Qed.

Theorem necessary f rs env x ds r :
  check_declarations f [] rs=Accept env -> Double.arity env 2 ->
  HeadDecide.decide env [x]=Some (ds,r) -> fits (length env) (length ds).
Proof.
  intros yes width hit.
  destruct (@simultaneous env (@Chronology.chronological f rs env yes) width)
    as (t & valid & _ & small & all).
  exists t. split;[exact valid|]. split;[exact small|exact (all x ds r hit)].
Qed.

Print Assumptions unit_register.
Print Assumptions gate.
Print Assumptions owner.
Print Assumptions empty.
Print Assumptions add.
Print Assumptions prefix.
Print Assumptions spelled.
Print Assumptions simultaneous.
Print Assumptions local_bound.
Print Assumptions necessary.
