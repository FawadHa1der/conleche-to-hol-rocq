(** A Scott diagonal for a neutral observer with any number of
    trailing arguments. The arguments may themselves mention the
    replaced variable. Drop them, then rebuild the entire observation
    around the proposed test inside the diagonal program. *)
From Stdlib Require Import Arith Lia.
From LeanPort Require Import PatternConfluence.
From Joint Require Import Arrows WeakHead Reduction Observe.
From Joint Require Scott.
Set Implicit Arguments.
Local Unset Lia Cache.
Local Abbreviation term:=(tm unit).
Local Abbreviation closed:=(@scoped unit 0).
Local Abbreviation path:=(VRTClosure wh_step).

Inductive spine : nat -> term -> Prop :=
| null : spine 0 (var 0)
| add n v x : spine n v -> spine (S n) (app v x).

Lemma cases v : scoped 1 v -> (forall z,~wh_step v z) ->
  (exists n,spine n v) \/ (exists b,v=lam tt b).
Proof.
  induction v as [i|[] b _|v ih x _];intros sc nf.
  - cbn in sc. replace i with 0 by lia. left. exists 0. constructor.
  - right. now exists b.
  - destruct (ih (proj1 sc) (fun z step=>nf _ (wh_app x step))) as [[n h]|[b ->]].
    + left. exists (S n). now constructor.
    + exfalso. exact (nf _ (wh_beta b x)).
Qed.

Fixpoint drop n (z:term) := match n with 0=>z | S k=>lam tt (drop k z) end.

Lemma push n z : drop (S n) z=drop n (lam tt z).
Proof. induction n;[reflexivity|]. exact (f_equal (lam tt) IHn). Qed.

Lemma weaken z : closed z -> forall n,scoped n z.
Proof. intro ok. induction n;[assumption|now apply CBN.weaken]. Qed.

Lemma scope n z d : scoped (n+d) z -> scoped d (drop n z).
Proof.
  induction n in d|-*;[trivial|]. intro sc. apply (IHn (S d)).
  now rewrite Nat.add_succ_r.
Qed.

Lemma skip n z d q : closed q -> sub d q (drop n z)=drop n (sub (n+d) q z).
Proof.
  intro ok. induction n in d|-*;[reflexivity|]. cbn [sub drop].
  rewrite (CBN.lift_closed ok),IHn,Nat.add_succ_r. reflexivity.
Qed.

Lemma continue t u x : path t u -> path (app t x) (app u x).
Proof.
  induction 1;[exact VRTC_rfl|]. eapply VRTC_tail;[eassumption|now apply wh_app].
Qed.

Lemma consumes n v p z : spine n v -> closed z -> path p (drop n z) ->
  path (sub 0 p v) z.
Proof.
  induction 1 as [|n v x shape ih] in z|-*;intros ok start;[exact start|].
  rewrite push in start. pose proof (ih (lam tt z) (CBN.weaken ok) start) as fn.
  refine (VRTC_tail (continue (sub 0 p x) fn) _).
  pose proof (wh_beta z (sub 0 p x)) as step. now rewrite (@CBN.sub_closed z 0 _ ok) in step.
Qed.

Lemma iff_path x y : path x y -> (wh_halts x <-> wh_halts y).
Proof. induction 1 as [|a b _ ih step];[reflexivity|]. now rewrite ih,(Scott.wh_iff step). Qed.

Definition test v d a b q:=app (lam tt v) (Scott.test d q a b).
Definition diagonal n v d a b:=lam tt (drop n (test v d a b (var n))).

Lemma scoped_test v d a b q : scoped 1 v -> closed d -> closed a -> closed b -> closed q ->
  closed (test v d a b q).
Proof. intros. exact (conj H (conj (conj (conj H0 H3) H1) H2)). Qed.

Lemma build n v d a b : scoped 1 v -> closed d -> closed a -> closed b ->
  closed (diagonal n v d a b).
Proof.
  intros sc hd ha hb. unfold diagonal. cbn [scoped]. apply scope.
  assert (idx:scoped (n+1) (@var unit n)) by (cbn;lia).
  exact (conj (@weaken (lam tt v) sc (n+1)) (conj (conj (conj (@weaken d hd (n+1)) idx)
    (@weaken a ha (n+1))) (@weaken b hb (n+1)))).
Qed.

Lemma law n v d a b q : scoped 1 v -> closed d -> closed a -> closed b -> closed q ->
  path (app (diagonal n v d a b) q) (drop n (test v d a b q)).
Proof.
  intros sc hd ha hb hq. unfold diagonal.
  refine (VRTC_head (wh_beta _ _) _). rewrite skip by assumption.
  replace (n+0) with n by lia.
  change (path (drop n (app (sub n q (lam tt v))
    (app (app (app (sub n q d) (sub n q (var n))) (sub n q a)) (sub n q b)))) (drop n (test v d a b q))).
  rewrite (@CBN.sub_closed (lam tt v) n q (@weaken (lam tt v) sc n)),
    (@CBN.sub_closed d n q (@weaken d hd n)), (@CBN.sub_closed a n q (@weaken a ha n)),
    (@CBN.sub_closed b n q (@weaken b hb n)).
  cbn [sub]. rewrite Nat.eqb_refl. exact VRTC_rfl.
Qed.

Section Observation.
Variable P:term->Prop.
Definition answers d:=forall t,closed t -> forall a b,closed a -> closed b ->
  (P (app t (Scott.code t)) -> (P (Scott.test d (Scott.code t) a b) <-> P a)) /\
  (~P (app t (Scott.code t)) -> (P (Scott.test d (Scott.code t) a b) <-> P b)).

Variables (n:nat) (v:term).
Hypotheses (sc:scoped 1 v) (head:spine n v)
  (eq:forall p,closed p -> (P p <-> wh_halts (sub 0 p v))).

Theorem embed z : closed z -> (P (drop n z) <-> wh_halts z).
Proof.
  intro ok. rewrite eq by (apply scope;now apply weaken).
  exact (iff_path (@consumes n v (drop n z) z head ok VRTC_rfl)).
Qed.

Theorem impossible d : closed d -> ~answers d.
Proof.
  intros hd dec. set (a:=drop n omega). set (b:=drop n identity).
  assert (ca:closed a) by (apply scope;cbn;lia).
  assert (cb:closed b) by (apply scope;cbn;lia).
  assert (no:~P a) by (unfold a;rewrite (embed _) by (cbn;lia);exact Scott.omega_never).
  assert (yes:P b) by (unfold b;rewrite (embed _) by (cbn;lia);exact Scott.identity_halts).
  set (t:=diagonal n v d a b). pose proof (@build n v d a b sc hd ca cb) as ct.
  set (q:=Scott.code t). pose proof (Scott.code_closed t) as cq.
  assert (same:P (app t q) <-> P (Scott.test d q a b)).
  { rewrite (eq _ (conj ct cq : closed (app t q))), (eq _ (conj (conj (conj hd cq) ca) cb : closed (Scott.test d q a b))).
    pose proof (@law n v d a b q sc hd ca cb cq) as first.
    pose proof (@scoped_test v d a b q sc hd ca cb cq) as valid.
    exact (iff_path (VRTC_tail (@consumes n v _ _ head valid first) (wh_beta _ _))). }
  destruct (dec t ct a b ca cb) as [on off].
  assert (bad:~P (app t q)) by (intro h;exact (no (proj1 (on h) (proj1 same h)))).
  exact (bad (proj2 same (proj2 (off bad) yes))).
Qed.
End Observation.

Print Assumptions cases.
Print Assumptions push.
Print Assumptions weaken.
Print Assumptions scope.
Print Assumptions skip.
Print Assumptions continue.
Print Assumptions consumes.
Print Assumptions iff_path.
Print Assumptions scoped_test.
Print Assumptions build.
Print Assumptions law.
Print Assumptions embed.
Print Assumptions impossible.
