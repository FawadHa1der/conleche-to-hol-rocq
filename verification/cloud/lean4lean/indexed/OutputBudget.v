(** Two independent rejection tests must be paid for even on
    adaptive paths. Whenever one is still missing, reserve room for
    it after the next detecting question. Both probes follow only the
    reference transcript, regardless of which alternative is tested. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import SemanticModel.
From Joint Require Import BothTotal.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Abbreviation val := vlevel_eval.

Definition fee (z s:bool) := (if z then 1 else 0)+(if s then 1 else 0).

Lemma zero n (t:strategy n) u w a b : n=0 -> result t u w=result t a b.
Proof. destruct t;[reflexivity|discriminate|discriminate]. Qed.

Lemma room n (t:strategy n) u w a b z s :
  (z=true -> result t u w<>result t a w) ->
  (s=true -> result t u w<>result t u b) -> fee z s<=n.
Proof.
  unfold fee. destruct t as [r|[|n] xs f|[|n] xs f];destruct z,s;cbn [result fee];try lia;
    try (intros lo hi;exfalso;apply (lo eq_refl);reflexivity);
    try (intros lo hi;exfalso;apply (hi eq_refl);reflexivity).
  - intros _ hi. exfalso. apply (hi eq_refl). apply zero;reflexivity.
  - intros lo _. exfalso. apply (lo eq_refl). apply zero;reflexivity.
Qed.

Section Path.
Variables (r v:VLevel) (low high:list nat -> bool).

Fixpoint probes n (t:strategy n) z s (input:bool) : list (list nat) :=
  match t with
  | return_bool _ => []
  | @ask_input m xs next =>
    let child := next (val xs r) in
    if low xs then probes child false s input else
    if fee z s <=? m then
      let tail := probes child z s input in if input then xs::tail else tail
    else []
  | @ask_output m xs next =>
    let child := next (val xs v) in
    if high xs then probes child z false input else
    if fee z s <=? m then
      let tail := probes child z s input in if input then tail else xs::tail
    else []
  end.

Lemma size n (t:strategy n) z s :
  length (probes t z s true)+length (probes t z s false)<=n-fee z s.
Proof.
  revert z s. induction t as [x|n xs f ih|n xs f ih];intros z s;cbn [probes length];[lia| |].
  - destruct (low xs).
    + specialize (ih (val xs r) false s). unfold fee in *. destruct z;lia.
    + specialize (ih (val xs r) z s). destruct (Nat.leb_spec (fee z s) n);cbn [length];lia.
  - destruct (high xs).
    + specialize (ih (val xs v) z false). unfold fee in *. destruct s;lia.
    + specialize (ih (val xs v) z s). destruct (Nat.leb_spec (fee z s) n);cbn [length];lia.
Qed.

Definition detects u f probes :=
  exists xs, In xs probes /\ val xs u<>val xs f.

Theorem saving n (t:strategy n) u w a b z s :
  (forall xs, low xs=true -> val xs u=val xs r) ->
  (forall xs, low xs=false -> val xs u=val xs a) ->
  (forall xs, high xs=true -> val xs w=val xs v) ->
  (forall xs, high xs=false -> val xs w=val xs b) ->
  result t u w<>result t r v ->
  (z=true -> result t u w<>result t a w) ->
  (s=true -> result t u w<>result t u b) ->
  detects u r (probes t z s true) \/ detects w v (probes t z s false).
Proof.
  intros silent zero cover signal. revert z s.
  induction t as [x|n xs f ih|n xs f ih];intros z s;cbn [result probes];[tauto| |].
  - intros hit lo hi. destruct (low xs) eqn:kind.
    + rewrite (silent xs kind) in hit,hi.
      exact (ih (val xs r) false s hit ltac:(discriminate) hi).
    + rewrite <-(zero xs kind) in lo.
      rewrite (proj2 (Nat.leb_le _ _) (@room n (f (val xs u)) u w a b z s lo hi)).
      destruct (Nat.eq_dec (val xs u) (val xs r)) as [same|diff].
      * rewrite same in hit,lo,hi.
        destruct (ih _ z s hit lo hi) as [[ys [m ne]]|other];[left|now right].
        exists ys. split;[now right|exact ne].
      * left. exists xs. split;[now left|exact diff].
  - intros hit lo hi. destruct (high xs) eqn:kind.
    + rewrite (cover xs kind) in hit,lo.
      exact (ih (val xs v) z false hit lo ltac:(discriminate)).
    + rewrite <-(signal xs kind) in hi.
      rewrite (proj2 (Nat.leb_le _ _) (@room n (f (val xs w)) u w a b z s lo hi)).
      destruct (Nat.eq_dec (val xs w) (val xs v)) as [same|diff].
      * rewrite same in hit,lo,hi.
        destruct (ih _ z s hit lo hi) as [other|[ys [m ne]]];[now left|right].
        exists ys. split;[now right|exact ne].
      * right. exists xs. split;[now left|exact diff].
Qed.

End Path.

Print Assumptions room.
Print Assumptions size.
Print Assumptions saving.
