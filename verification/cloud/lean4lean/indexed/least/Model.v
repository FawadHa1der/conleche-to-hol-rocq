(** Exact ordinary weak-head contraction counts by a total structural
    interpreter. No recursion over reducts, evaluation fuel, or proof
    of termination is an input. The arbitrary defaults on ill-typed
    data are outside the correctness statement. *)
From Stdlib Require Import List Arith Bool Lia Eqdep_dec.
From LeanPort Require Import SemanticModel PatternConfluence EnvDeclTheory.
From Joint Require Import Arrows WeakHead LabelledProgram ArrowMachine
  DLeafAlgebra DLeafSimple.
From Joint Require DLeafRealize DLeafDecide.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Unset Lia Cache.

Fixpoint value (A:formula) : Type :=
  match A with
  | arrow a b => (nat * (value a -> value b))%type
  | _ => nat
  end.

Fixpoint inert (A:formula) : value A :=
  match A return value A with
  | arrow a b => (0,fun _ : value a => inert b)
  | _ => 0
  end.

Definition time (A:formula) : value A -> nat :=
  match A return value A -> nat with
  | arrow a b => @fst nat (value a -> value b)
  | _ => fun n=>n
  end.

(** One expansion costs one contraction both when observed now
    and when the function is supplied with further arguments. *)
Fixpoint delay (A:formula) : value A -> value A :=
  match A return value A -> value A with
  | arrow a b => fun p => (S (fst p),fun x=>@delay b (snd p x))
  | _ => S
  end.

Definition ends (n:nat) t :=
  exists y,ticks n t y /\ forall z,~wh_step y z.

Fixpoint realizes (A:formula) (t:tm unit) : value A -> Prop :=
  match A return value A -> Prop with
  | arrow a b => fun v => ends (fst v) t /\
      forall x w,@realizes a x w -> @realizes b (app t x) (snd v w)
  | _ => fun n=>ends n t
  end.

Lemma finish A t v : @realizes A t v -> ends (@time A v) t.
Proof. destruct A;cbn [realizes time];tauto. Qed.

Lemma prior t u n : wh_step t u -> ends n u -> ends (S n) t.
Proof. intros h [y [p q]]. exists y. split;[exact (ticks_more h p)|exact q]. Qed.

Lemma expand A t u v : wh_step t u -> @realizes A u v -> @realizes A t (@delay A v).
Proof.
  induction A as [d|a ih|a ia b ib] in t,u,v|-*;intros h ok;
    try exact (prior h ok).
  split;[exact (prior h (proj1 ok))|]. intros x w hx.
  exact (ib _ _ _ (wh_app x h) (proj2 ok x w hx)).
Qed.

Lemma variable A t : DLeafRealize.stuck t -> @realizes A t (inert A).
Proof.
  induction A as [d|a ia|a ia b ib] in t|-*;intro q;
    try exact (ex_intro _ _ (conj (ticks_done t) (DLeafRealize.stopped q)) : ends 0 t).
  split;[exists t;exact (conj (ticks_done t) (DLeafRealize.stopped q))|].
  intros x w _. apply ib. now constructor.
Qed.

Definition box := {A:formula & value A}.
Definition pack A (v:value A) : box := existT value A v.
Definition cast (A B:formula) (e:A=B) (v:value A) : value B :=
  eq_rect _ value v _ e.
Definition get (A:formula) (x:box) : value A :=
  match DLeafDecide.eq_formula (projT1 x) A with
  | Specif.left e => @cast (projT1 x) A e (projT2 x)
  | Specif.right _ => inert A
  end.
Lemma unpack A v : get A (@pack A v)=v.
Proof.
  unfold get,pack. cbn [projT1 projT2].
  destruct (DLeafDecide.eq_formula A A) as [e|ne];[|contradiction].
  rewrite (UIP_dec DLeafDecide.eq_formula e eq_refl). reflexivity.
Qed.

Definition use (f x:box) : box :=
  match f with
  | existT _ A v =>
    match A as X return value X -> box with
    | arrow a b => fun p => @pack b (snd p (get a x))
    | _ => fun _ => x
    end v
  end.
Definition consV (x:box) (s:nat -> box) i :=
  match i with 0=>x | S j=>s j end.

Section Labels.
Variable bit:nat -> bool.

Fixpoint eval (t:tm tree) (s:nat -> box) : box :=
  match t with
  | var i => s i
  | lam a b =>
    let A:=classify bit a in
    let body:=fun x:value A => eval b (consV (@pack A x) s) in
    let B:=projT1 (body (inert A)) in
    @pack (arrow A B) (0,fun x=>@delay B (get B (body x)))
  | app f x => use (eval f s) (eval x s)
  end.

Definition fits (G:list tree) (r:nat -> tm unit) (s:nat -> box) :=
  forall i a,nth_error G i=Some a ->
    exists v,s i=@pack (classify bit a) v /\ @realizes (classify bit a) (r i) v.

Lemma push G r s a x v : fits G r s -> @realizes (classify bit a) x v ->
  fits (a::G) (DLeafRealize.push x r) (consV (@pack (classify bit a) v) s).
Proof.
  intros ok h [|i] A hit.
  - injection hit as <-. exists v. now split.
  - exact (ok i A hit).
Qed.

Theorem fundamental G t T : typed (compatible bit) G t T ->
  forall r s, fits G r s -> exists v,eval t s=@pack (classify bit T) v /\
    @realizes (classify bit T) (DLeafRealize.plug 0 r (forget t)) v.
Proof.
  intro h. induction h as [G i T slot|G a b c ty ih|G a f x c yf ih yx ix|G t a c ty ih eq];
    intros r s ok.
  - cbn [eval forget label DLeafRealize.plug DLeafRealize.up Nat.ltb].
    rewrite Nat.sub_0_r. exact (ok i T slot).
  - destruct (ih _ _ (@push G r s a (var 0) _ ok
        (variable (classify bit a) (DLeafRealize.neutral 0)))) as (z & base & _).
    cbn [eval classify]. rewrite base. cbn [projT1 pack]. eexists. split;[reflexivity|].
    split.
    + eexists. split;[constructor|intros y step;inversion step].
    + intros x w good. cbn [snd]. destruct (ih _ _ (@push G r s a x w ok good)) as (v & eq & rel).
      rewrite eq,unpack. eapply expand;[apply wh_beta|].
      exact (eq_ind_r (fun t=>@realizes (classify bit c) t v) rel
        (@DLeafRealize.compose 0 r (forget b) x)).
  - destruct (ih r s ok) as (v & l & h). destruct (ix r s ok) as (w & p & q).
    cbn [classify] in l,h. cbn [eval]. rewrite l,p. cbn [use pack]. rewrite unpack.
    eexists. split;[reflexivity|exact (proj2 h _ _ q)].
  - unfold compatible in eq. rewrite <-eq. exact (ih r s ok).
Qed.

Definition free G i :=
  match nth_error G i with
  | Some a=>@pack (classify bit a) (inert (classify bit a))
  | None=>@pack (point false) 0
  end.
Definition steps G t :=
  let v:=eval t (free G) in @time (projT1 v) (projT2 v).

Theorem exact G t a : typed (compatible bit) G t a -> ends (steps G t) (forget t).
Proof.
  intro ty. assert (ok:fits G (@var unit) (free G)).
  { intros i b slot. unfold free. rewrite slot. eexists. split;[reflexivity|].
    apply variable. constructor. }
  destruct (fundamental ty ok) as (v & eq & rel).
  rewrite DLeafRealize.unchanged in rel. unfold steps. rewrite eq. exact (@finish _ _ _ rel).
Qed.
End Labels.

Print Assumptions finish.
Print Assumptions prior.
Print Assumptions expand.
Print Assumptions variable.
Print Assumptions unpack.
Print Assumptions push.
Print Assumptions fundamental.
Print Assumptions exact.
