(** Exact scope of the static batch guard. A rejected spine always
    has a closed raw argument separating the local results at fuel
    two. The witness ignores all operands left in the spine. *)
From Stdlib Require Import List Bool Arith Lia.
From LeanPort Require Import Syntax Checker EagerPolicy WhnfPolicy.
From Beta Require Batch.
Import ListNotations.
Set Implicit Arguments.
Local Unset Lia Cache.

Definition tower0:=ELam NameAnon BDefault (ESort LZero) (ESort LZero).
Fixpoint tower n :=
  match n with
  | 0=>tower0
  | S k=>ELam NameAnon BDefault (ESort LZero) (tower k)
  end.

Lemma closed n d : Syntax.scoped d (tower n)=true.
Proof. induction n in d|-*;[reflexivity|exact (IHn (S d))]. Qed.

Lemma raised n k j : lift k j (tower n)=tower n.
Proof. induction n in j|-*;[reflexivity|cbn [tower lift];now rewrite IHn]. Qed.

Lemma plug args vs :
  core_beta_collect (tower (length args)) args vs=tower0.
Proof. induction args in vs|-*;[now destruct vs|exact (IHargs (a::vs))]. Qed.

Lemma out vs : instantiate_many (EBVar (length vs)) vs=EBVar 0.
Proof.
  replace (instantiate_many (EBVar (length vs)) vs) with (subst_many 0 vs (EBVar (length vs)))
    by (destruct vs;reflexivity).
  cbn [subst_many]. rewrite Nat.sub_0_r.
  assert (missing:nth_error vs (length vs)=None) by (apply nth_error_None;lia).
  now rewrite missing,Nat.sub_diag.
Qed.

Lemma variable n i : subst i (tower n) (EBVar i)=tower n.
Proof. cbn [subst]. rewrite Nat.eqb_refl. destruct i;[reflexivity|apply raised]. Qed.

Lemma witness h args vs : Batch.guarded h args (length vs)=false ->
  exists n tail,tail<>[] /\
    core_beta_collect (subst (length vs) (tower n) h)
      (map (subst 0 (tower n)) args) (map (subst 0 (tower n)) vs)=tower0 /\
    instantiate (core_beta_collect h args vs) (tower n)=core_apps (tower n) tail.
Proof.
  induction args as [|a args ih] in h,vs|-*;[now destruct h|].
  destruct h;try discriminate.
  - cbn [Batch.guarded]. rewrite negb_false_iff,Nat.eqb_eq. intros ->.
    set (k:=length (a::args)).
    exists k,(map (subst 0 (tower k)) (a::args)). split;[discriminate|]. split.
    + rewrite variable. pose proof (@plug (map (subst 0 (tower k)) (a::args))
        (map (subst 0 (tower k)) vs)) as same. now rewrite length_map in same.
    + rewrite Batch.neutral by reflexivity. rewrite out. unfold instantiate.
      now rewrite Batch.apps.
  - exact (ih h2 (a::vs)).
Qed.

Definition redex n bi A b a xs:=core_apps (ELam n bi A b) (a::xs).
Definition early n bi A b a xs:=EMData (core_beta (ELam n bi A b) (a::xs)).

Section Local.
Variables (mode:reduction_mode) (env:environment) (ps:list name) (g:context) (cheap:bool).
Local Abbreviation local f := (whnf_core_method (checker_mode mode f env ps) cheap g).

Lemma starve n tail : tail<>[] -> local 1 (core_apps (tower n) tail)=Decline OutOfFuel.
Proof.
  destruct tail as [|a xs];[contradiction|]. intro. destruct n;apply Batch.batch.
Qed.

Theorem fail n bi A b a xs : Batch.guarded b xs 1=false ->
  exists x,Syntax.scoped 0 x=true /\
    local 2 (instantiate (redex n bi A b a xs) x)=Accept tower0 /\
    local 2 (instantiate (early n bi A b a xs) x)=Decline OutOfFuel.
Proof.
  intros no. destruct (@witness (ELam n bi A b) (a::xs) [] no)
    as (k & tail & ne & normal & more).
  exists (tower k). split;[apply closed|]. split.
  - unfold redex,instantiate. rewrite Batch.apps. cbn [map subst]. rewrite Batch.batch.
    change (local 1 (core_beta_collect (subst (@length expr []) (tower k) (ELam n bi A b))
      (map (subst 0 (tower k)) (a::xs)) (map (subst 0 (tower k)) []))=Accept tower0).
    now rewrite normal.
  - change (local 1 (instantiate (core_beta_collect (ELam n bi A b) (a::xs) []) (tower k))=Decline OutOfFuel).
    rewrite more. now apply starve.
Qed.

Theorem exact n bi A b a xs :
  Batch.guarded b xs 1=true <->
  forall x f,local f (instantiate (redex n bi A b a xs) x)=
            local f (instantiate (early n bi A b a xs) x).
Proof.
  split.
  - intros ok x [|f];[reflexivity|]. unfold redex,instantiate at 1.
    rewrite Batch.apps. cbn [map subst]. rewrite Batch.batch. symmetry.
    exact (f_equal (local f) (@Batch.collect x (ELam n bi A b) (a::xs) [] ok)).
  - intro same. destruct (Batch.guarded b xs 1) eqn:ok;[reflexivity|].
    destruct (@fail n bi A b a xs ok) as (x & _ & good & bad).
    specialize (same x 2). congruence.
Qed.
End Local.

Print Assumptions closed.
Print Assumptions raised.
Print Assumptions plug.
Print Assumptions out.
Print Assumptions variable.
Print Assumptions witness.
Print Assumptions starve.
Print Assumptions fail.
Print Assumptions exact.
