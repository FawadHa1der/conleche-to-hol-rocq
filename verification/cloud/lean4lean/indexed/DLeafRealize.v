(** Weak-head normalization of simply typed open programs by a
    reducibility argument on the erased source. No normalization
    hypothesis about LeanPort is needed. *)
From Stdlib Require Import List Arith Lia.
From LeanPort Require Import SemanticModel PatternConfluence EnvDeclTheory.
From Joint Require Import Arrows WeakHead Reduction LabelledProgram DLeafAlgebra DLeafSimple.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Fixpoint up (n:nat) (x:tm unit) :=
  match n with 0 => x | S k => lift 0 (up k x) end.

Definition push (x:tm unit) (s:nat -> tm unit) i :=
  match i with 0 => x | S k => s k end.

Fixpoint plug (n:nat) (s:nat -> tm unit) (t:tm unit) : tm unit :=
  match t with
  | var i => if i <? n then var i else up n (s (i-n))
  | lam _ b => lam tt (plug (S n) s b)
  | app a b => app (plug n s a) (plug n s b)
  end.

Lemma render_up n x : render (up n x) = vliftN n 0 (render x).
Proof.
  induction n;[now rewrite vliftN_zero|].
  cbn [up]. now rewrite render_lift, IHn,vliftN_comp.
Qed.

Lemma remove n x y : sub n (up n x) (up (S n) y) = up n y.
Proof.
  apply render_inj.
  rewrite (@render_sub _ n _ (render x) (render_up n x)),!render_up.
  apply vinst_vliftN_zero.
Qed.

Lemma compose n s t x :
  sub n (up n x) (plug (S n) s t) = plug n (push x s) t.
Proof.
  revert n. induction t as [i|[] b ih|a ia b ib];intro n;cbn [plug].
  - destruct (Nat.ltb_spec i n) as [lt|ge].
    + rewrite (proj2 (Nat.ltb_lt i (S n)) ltac:(lia)).
      cbn [sub]. rewrite (proj2 (Nat.eqb_neq i n) ltac:(lia)),
        (proj2 (Nat.ltb_ge n i) ltac:(lia)). reflexivity.
    + destruct (Nat.ltb_spec i (S n)) as [le|gt].
      * replace i with n by lia. cbn [sub]. now rewrite Nat.eqb_refl,Nat.sub_diag.
      * rewrite remove. replace (i-n) with (S (i-S n)) by lia. reflexivity.
  - cbn [sub]. f_equal. exact (ih (S n)).
  - cbn [sub]. now rewrite ia,ib.
Qed.

Lemma unchanged n t : plug n (@var unit) t = t.
Proof.
  revert n. induction t as [i|[] b ih|a ia b ib];intro n;cbn [plug].
  - destruct (Nat.ltb_spec i n);[reflexivity|].
    apply render_inj. rewrite render_up. cbn [render vliftN].
    unfold vliftVar. rewrite (proj2 (Nat.ltb_ge (i-n) 0) ltac:(lia)). f_equal. lia.
  - now rewrite ih.
  - now rewrite ia,ib.
Qed.

Fixpoint red (A:formula) (t:tm unit) : Prop :=
  match A with
  | arrow a b => wh_halts t /\ forall x, red a x -> red b (app t x)
  | _ => wh_halts t
  end.

Lemma terminates A t : red A t -> wh_halts t.
Proof. destruct A;cbn [red];tauto. Qed.

Lemma prior t u : wh_step t u -> wh_halts u -> wh_halts t.
Proof.
  intros step [z [path endp]]. exists z. split;[exact (VRTC_head step path)|exact endp].
Qed.

Lemma expand A t u : wh_step t u -> red A u -> red A t.
Proof.
  revert t u. induction A as [d|a ia|a ia b ib];intros t u step good;
    try exact (prior step good).
  split;[exact (prior step (proj1 good))|].
  intros x hx. exact (ib _ _ (wh_app x step) (proj2 good x hx)).
Qed.

Inductive stuck : tm unit -> Prop :=
| neutral i : stuck (var i)
| spine t x : stuck t -> stuck (app t x).

Lemma stopped t : stuck t -> forall y, ~wh_step t y.
Proof.
  induction 1;intros y step;inversion step;subst.
  - inversion H.
  - eapply IHstuck; eassumption.
Qed.

Lemma neutral_red A t : stuck t -> red A t.
Proof.
  revert t. induction A as [d|a ia|a ia b ib];intros t h;
    try exact (ex_intro _ _ (conj VRTC_rfl (stopped h)) : wh_halts t).
  split;[exists t;exact (conj VRTC_rfl (stopped h))|].
  intros x _. apply ib. now constructor.
Qed.

Section Labels.
Variable bit : nat -> bool.
Definition fits (s:nat -> tm unit) (G:list tree) :=
  forall i A, nth_error G i = Some A -> red (classify bit A) (s i).

Lemma fundamental G t T : typed (compatible bit) G t T -> forall s, fits s G ->
  red (classify bit T) (plug 0 s (forget t)).
Proof.
  intro d. induction d;intros s ok.
  - cbn [forget label plug up Nat.ltb]. rewrite Nat.sub_0_r. now apply (ok i T).
  - cbn [forget label plug classify red]. split.
    + eexists. split;[exact VRTC_rfl|intros y step;inversion step].
    + intros x good. eapply expand;[apply wh_beta|].
      pose proof (@compose 0 s (forget b) x) as repl. unfold forget in repl. cbn [up] in repl. rewrite repl.
      apply IHd. intros [|i] A' slot.
      * injection slot as <-. exact good.
      * exact (ok i A' slot).
  - exact (proj2 (IHd1 s ok) _ (IHd2 s ok)).
  - unfold compatible in H. rewrite <-H. now apply IHd.
Qed.

Theorem normal G t T : typed (compatible bit) G t T -> wh_halts (forget t).
Proof.
  intro d. pose proof (@fundamental G t T d (@var unit)
    (fun i A _ => neutral_red _ (neutral i))) as h.
  rewrite unchanged in h. exact (@terminates _ _ h).
Qed.
End Labels.

Print Assumptions render_up.
Print Assumptions remove.
Print Assumptions compose.
Print Assumptions unchanged.
Print Assumptions terminates.
Print Assumptions prior.
Print Assumptions expand.
Print Assumptions stopped.
Print Assumptions neutral_red.
Print Assumptions fundamental.
Print Assumptions normal.
