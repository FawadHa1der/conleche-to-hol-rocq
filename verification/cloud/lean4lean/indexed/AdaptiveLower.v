(** Finite adversary for unrestricted adaptive queries on three
    parameters. Four full rank triples still leave a collision. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import SemanticModel.
From Joint Require Import SharedLevel LevelPeak LevelAxis RayLabels RaySmall RayMinimum.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Abbreviation val := vlevel_eval.
From Joint Require Import MaskCount AdaptiveSupport.
From Joint Require Import AdaptiveTests.
From Joint Require Import AdaptiveOrder.

Definition slice (us:list VLevel) q a := filter (fun u => val q u =? a) us.

(** Use conditionals so the VM can skip failed continuations. *)
Fixpoint some {T} (p:T -> bool) (xs:list T) :=
  match xs with [] => false | x::ys => if p x then true else some p ys end.
Fixpoint every {T} (p:T -> bool) (xs:list T) :=
  match xs with [] => true | x::ys => if p x then every p ys else false end.

Fixpoint hard n (us:list VLevel) : bool :=
  match us with
  | u::v::_ =>
    match n with
    | 0 => some (fun q => negb (val q u =? val q v)) orders
    | S k => every (fun q => some (fun a => hard k (slice us q a)) [1;2;0;3]) orders
    end
  | _ => false
  end.

Definition roots :=
  let x := VLParam 0 in let y := VLParam 1 in let z := VLParam 2 in
  [VLZero;
   x;
   y;
   z;
   (VLMax y x);
   (VLIMax x y);
   (VLIMax y x);
   (VLMax z x);
   (VLIMax x z);
   (VLIMax z x);
   (VLMax z y);
   (VLIMax y z);
   (VLIMax z y);
   (VLMax (VLMax y x) z);
   (VLIMax z (VLMax y x));
   (VLIMax (VLMax y x) z);
   (VLMax (VLIMax x y) z);
   (VLIMax z (VLIMax x y));
   (VLIMax (VLIMax x y) z);
   (VLMax (VLIMax y x) z);
   (VLIMax z (VLIMax y x));
   (VLIMax (VLIMax y x) z);
   (VLIMax y (VLMax z x));
   (VLMax (VLIMax x z) y);
   (VLIMax (VLIMax x z) y);
   (VLMax (VLIMax x z) (VLIMax x y));
   (VLMax (VLIMax z x) y);
   (VLIMax (VLIMax z x) y);
   (VLMax (VLIMax y z) x);
   (VLIMax (VLIMax y z) x);
   (VLMax (VLIMax z y) x);
   (VLIMax (VLIMax z y) x);
   (VLMax (VLIMax (VLIMax x y) z) y);
   (VLMax (VLIMax (VLIMax y x) z) x);
   (VLMax (VLIMax (VLIMax z x) y) x)].

Lemma closed : forall u, In u roots -> admitted 3 u.
Proof.
  intros u m. unfold roots in m. cbn [In] in m.
  repeat destruct m as [<-|m];try contradiction;unfold admitted;cbn;intuition lia.
Qed.

Theorem check : hard 4 roots = true.
Proof. vm_compute. reflexivity. Qed.

Lemma find {T} (p:T -> bool) xs : some p xs = true -> exists x, In x xs /\ p x = true.
Proof.
  induction xs as [|x xs ih];[discriminate|]. cbn [some].
  destruct (p x) eqn:h.
  - intro. exists x. split;[now left|assumption].
  - intro hit. destruct (ih hit) as [y [m r]]. exists y. split;[now right|assumption].
Qed.

Lemma apply_all {T} (p:T -> bool) xs : every p xs = true -> forall x, In x xs -> p x = true.
Proof.
  induction xs as [|x xs ih];[contradiction|]. cbn [every].
  destruct (p x) eqn:h;[|discriminate]. intros ok y [<-|m];[assumption|exact (ih ok y m)].
Qed.

Inductive machine : nat -> Type :=
| done (result:bool) : machine 0
| step n (query:list nat) (next:answers -> machine n) : machine (S n).

Fixpoint ask n (t:machine n) (input:list nat -> answers) : bool :=
  match t with
  | done b => b
  | @step _ q f => ask (f (input q)) input
  end.

Lemma collision n (t:machine n) us :
  (forall u, In u us -> admitted 3 u) -> hard n us = true ->
  exists u v, In u us /\ In v us /\ ~vlevel_equiv u v /\
    ask t (row u v u) = ask t (row u u u).
Proof.
  revert us. induction t as [out|n q next ih];intros [|x [|y ys]] wf h;try discriminate.
  - cbn [hard] in h. destruct (@find _ _ _ h) as [p [_ diff]].
    exists x,y. split;[now left|]. split;[now right;left|].
    split;[intro eq;apply negb_true_iff,Nat.eqb_neq in diff;exact (diff (eq p))|reflexivity].
  - set (us:=x::y::ys) in *. destruct (rank q) as [p [f [mem fit]]].
    change (every (fun r => some (fun a => hard n (slice us r a)) [1;2;0;3]) orders = true) in h.
    pose proof (@apply_all _ _ _ h _ mem) as response.
    destruct (@find _ _ _ response) as [a [_ work]].
    assert (share : forall u, In u (slice us p a) -> In u us /\ val q u = f a).
    { intros u z. apply filter_In in z as [m eq]. apply Nat.eqb_eq in eq.
      split;[assumption|]. rewrite (transfer fit (wf u m)),eq. reflexivity. }
    destruct (ih (f a,f a,f a) _ (fun u m => wf u (proj1 (share u m))) work)
      as (u & v & a1 & a2 & ne & same).
    destruct (share u a1) as [m eq],(share v a2) as [k eq'].
    exists u,v. split;[assumption|]. split;[assumption|]. split;[assumption|].
    cbn [ask]. unfold row at 1 3. rewrite eq,eq'. exact same.
Qed.

Theorem lower (t:machine 4) :
  ~ (forall u v w, admitted 3 u -> admitted 3 v -> admitted 3 w ->
      (ask t (row u v w) = true <-> vlevel_equiv u v /\ vlevel_equiv u w)).
Proof.
  intro works. destruct (collision t closed check) as (u & v & a & b & ne & same).
  pose proof (closed a) as hu. pose proof (closed b) as hv.
  apply ne. refine (proj1 (proj1 (works _ _ _ hu hv hu) _)). rewrite same.
  apply (proj2 (works _ _ _ hu hu hu)). split;apply vlevel_equiv_refl.
Qed.

Print Assumptions closed.
Print Assumptions check.
Print Assumptions find.
Print Assumptions apply_all.
Print Assumptions collision.
Print Assumptions lower.
