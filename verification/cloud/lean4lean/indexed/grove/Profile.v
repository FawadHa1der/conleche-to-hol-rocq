(** Joint spectrum of admission, rounds and evaluation depth. Prices
    measure all three costs separately, before fixing a policy cap. *)
From Stdlib Require Import List Arith Lia.
From Weave Require Pair Iter.
From Weave Require Import Witness.
From Grove Require Admit Erase Eval Extremal Peak Shallow.
From Grove Require Import Forest.
Import ListNotations.
Set Implicit Arguments.
Local Unset Lia Cache.

Definition extra x:=Admit.peak x-5.
Definition has x e w d:=extra x=e /\ uses x=w /\ Eval.depth x=d.
Definition minimum e w :=
  match w with
  | 0=>3
  | 1=>if e=?0 then 3 else 4
  | _=>if e=?0 then 4 else 5
  end.

Lemma lower x : minimum (extra x) (uses x)<=Eval.depth x.
Proof.
  destruct x as [|q x];[apply le_n|].
  pose proof (Shallow.positive q x) as lo.
  pose proof (Erase.cases (push q x)) as data.
  assert (short:Erase.cost (push q x)=Erase.active 1 ->
    1<uses (push q x) -> extra (push q x)=0).
  { intros eq many. unfold extra. now rewrite (@Shallow.live q x 1 eq eq_refl many). }
  unfold Eval.depth.
  destruct (Erase.cost (push q x)) as [h|h];cbn [Shallow.time] in lo.
  - rewrite (proj1 data). cbn [minimum]. lia.
  - destruct (uses (push q x)) as [|[|u]];cbn [minimum];
      try destruct (Nat.eqb_spec (extra (push q x)) 0);try lia.
    destruct (Nat.eq_dec h 1);[subst h;exfalso;apply n;apply short;[reflexivity|lia]|lia].
Qed.

Lemma pad n x e w d : has x e w d -> has (Extremal.pad n x) e w (n+d).
Proof.
  intros [charge [calls depth]]. unfold has,extra. rewrite Extremal.checks,Extremal.count.
  split;[assumption|]. split;[assumption|]. subst d.
  induction n as [|n ih];[reflexivity|].
  change (Eval.depth (push (num 1) (Extremal.pad n x))=S (n+Eval.depth x)).
  rewrite <-ih. generalize (Extremal.pad n x) as y. intro y. unfold Eval.depth.
  change (Erase.cost (push (num 1) y)) with (Erase.scale 1 (Erase.cost y)).
  destruct (Erase.cost y);cbn [Erase.scale];lia.
Qed.

Definition hidden e:=Peak.comb 0 0 (e+3).
Definition waste e x:=push (join (num 0) (hidden e)) x.

Lemma expensive e x w d : has x 0 w d -> has (waste e x) e w (S d).
Proof.
  intros [charge [calls depth]]. unfold has,waste,extra,hidden. unfold extra in charge.
  split.
  - cbn [Admit.peak Admit.height]. rewrite Peak.depth_comb. lia.
  - split.
    + cbn [uses value Nat.pow]. lia.
    + subst d. unfold Eval.depth.
      change (Erase.cost (push (join (num 0) (Peak.comb 0 0 (e+3))) x)) with
        (Erase.bump (Erase.cost x)).
      destruct (Erase.cost x);reflexivity.
Qed.

Lemma none e : has (push (num 0) (push (hidden e) base)) e 0 3.
Proof.
  unfold has,extra,hidden. split;[|now split].
  cbn [Admit.peak Admit.height]. rewrite Peak.depth_comb. lia.
Qed.

Lemma several w : 1<=w -> has (push (num w) base) 0 w 4.
Proof.
  intros pos. destruct w;[lia|]. unfold has,extra. split;[reflexivity|].
  split;[cbn [uses value];lia|reflexivity].
Qed.

Lemma attain e w : exists x,has x e w (minimum e w).
Proof.
  destruct w as [|[|w]].
  - eexists. apply none.
  - destruct e as [|e].
    + exists base. repeat split.
    + exists (waste (S e) base). exact (@expensive (S e) base 1 3 ltac:(repeat split)).
  - destruct e as [|e].
    + exists (push (num (S (S w))) base). apply several;lia.
    + exists (waste (S e) (push (num (S (S w))) base)).
      exact (@expensive (S e) _ _ 4 (@several (S (S w)) ltac:(lia))).
Qed.

Theorem spectrum e w d : (exists x,has x e w d) <-> minimum e w<=d.
Proof.
  split.
  - intros (x&<-&<-&<-). apply lower.
  - intro le. destruct (attain e w) as (x&ok).
    pose proof (@pad (d-minimum e w) x e w _ ok) as hit.
    rewrite Nat.sub_add in hit by assumption. now exists (Extremal.pad (d-minimum e w) x).
Qed.

Theorem interface e w d :
  (exists x, (forall f,Pair.executes b op b Iter.pass (top x) [] id f <-> 2+e<=f) /\
    Eval.rounds x=w+2 /\ Eval.depth x=d) <-> minimum e w<=d.
Proof.
  rewrite <-spectrum. split.
  - intros (x&curve&round&depth). unfold Eval.rounds in round. exists x.
    pose proof (curve (2+e)) as a. pose proof (curve (2+extra x)) as z.
    unfold has,extra in *. rewrite Admit.exact in a,z. lia.
  - intros (x&<-&<-&<-). exists x. split;[intro;apply Admit.exact|now split].
Qed.

Print Assumptions lower.
Print Assumptions pad.
Print Assumptions expensive.
Print Assumptions none.
Print Assumptions several.
Print Assumptions attain.
Print Assumptions spectrum.
Print Assumptions interface.
