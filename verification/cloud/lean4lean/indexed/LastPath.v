(** A positive alternative with latest first disagreement sees all
    necessary distinctions on its own path, including the last one. *)
From Stdlib Require Import List Arith Lia Bool.
From LeanPort Require Import Syntax SemanticModel.
From Joint Require Import SharedLevel HiddenModel HiddenCount.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Abbreviation val := vlevel_eval.


Fixpoint until n (a:machine n) f g : list (list nat) :=
  match a with
  | stop _ => []
  | query x next => x :: if val x f=?val x g
      then until (next (val x f)) f g else []
  end.

Lemma initial n (a:machine n) f g :
  exists l r,transcript a f=until a f g++l /\ transcript a g=until a f g++r.
Proof.
  induction a as [b|n x next ih];[now exists [],[]|].
  cbn [transcript until]. destruct (Nat.eqb_spec (val x f) (val x g)).
  - rewrite e. destruct (ih (val x g)) as (l & r & eq & ok).
    exists l,r. cbn. now rewrite eq,ok.
  - do 2 eexists. now split.
Qed.

Lemma detects n (a:machine n) f g : run a f<>run a g ->
  exists x,In x (until a f g) /\ val x g<>val x f.
Proof.
  induction a as [b|n x next ih];cbn [run until];[tauto|].
  destruct (Nat.eqb_spec (val x f) (val x g)) as [same|ne].
  - rewrite same. intro diff. destruct (ih _ diff) as (y & hit & d).
    exists y. split;[now right|assumption].
  - intro. exists x. split;[now left|congruence].
Qed.

Lemma shorter {T:Type} (xs ys r s:list T) : xs++r=ys++s ->
  length xs<=length ys -> incl xs ys.
Proof.
  revert ys. induction xs as [|x xs ih];intros [|y ys] eq le z m;try contradiction.
  - cbn in le. lia.
  - injection eq as <- eq. destruct m as [<-|hit];[now left|].
    right. apply (ih ys eq);[cbn in le;lia|assumption].
Qed.

Lemma largest {T:Type} (score:T->nat) ts : ts<>[] ->
  exists i,In i ts /\ forall j,In j ts -> score j<=score i.
Proof.
  induction ts as [|t ts ih];[tauto|]. intro.
  destruct ts as [|z ts];[exists t;split;[now left|intros j [<-|[]];lia]|].
  destruct (ih ltac:(discriminate)) as (i & m & bound).
  destruct (le_dec (score t) (score i)).
  - exists i. split;[now right|]. intros j [<-|mem];auto.
  - exists t. split;[now left|]. intros j [<-|mem];[lia|specialize (bound j mem);lia].
Qed.

Theorem last {T:Type} (ts:list T) n (a:machine n) f (g:T->VLevel) :
  ts<>[] -> (forall i,In i ts -> run a f<>run a (g i)) ->
  exists i,In i ts /\ forall j,In j ts ->
    exists x,In x (transcript a (g i)) /\ val x (g j)<>val x f.
Proof.
  intros ne diff.
  destruct (@largest T (fun i=>length (until a f (g i))) ts ne) as (i & mi & high).
  exists i. split;[assumption|]. intros j mj.
  destruct (@detects n a f (g j) (diff j mj)) as (x & mx & sees).
  destruct (initial a f (g i)) as (l & r & eq & ok).
  destruct (initial a f (g j)) as (s & _ & eq' & _).
  exists x. split;[|assumption]. rewrite ok,in_app_iff. left.
  exact (@shorter _ _ _ s l (eq_trans (eq_sym eq') eq) (high j mj) x mx).
Qed.

Print Assumptions initial.
Print Assumptions detects.
Print Assumptions last.
