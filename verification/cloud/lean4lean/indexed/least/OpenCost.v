(** Every final charge occurs at every least depth. Keep the same
    telescope and result type. Checking and even pairwise checked
    equality require a single fuel depending only on the result tree. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker SemanticModel DeclarativeTyping
  TypingLemmas PatternConfluence EnvDeclTheory.
From Joint Require Import Arrows ArrowMachine BottomWorld BottomView AtomCost.
From Joint Require BottomCost BottomCheck BottomCompare BottomSelfBill
  BottomRaw BottomDecision BottomRawInfer DLeafSimple DLeafMachine.
From Beta Require Batch.
From Relay Require GraphResult Diagonal.
From Least Require Open.
Import ListNotations.
Set Implicit Arguments.
Local Unset Lia Cache.

Inductive final := Bare | Applied | Skipped.
Definition surcharge c:= match c with Bare=>1 | Applied=>2 | Skipped=>3 end.

Section Fixed.
Variable a:Arrows.tree.
Definition G:=[arr a a;a].
Definition seed c : tm Arrows.tree :=
  match c with
  | Bare=>var 1
  | Applied=>app (var 0) (var 1)
  | Skipped=>app (app (lam a (var 1)) (var 1)) (var 1)
  end.
Fixpoint item k c:=
  match k with 0=>seed c | S i=>app (lam a (var 0)) (item i c) end.
Definition out c:=body (seed (match c with Bare=>Bare | _=>Applied end)).

Lemma typing k c : typed (DLeafSimple.compatible bit) G (item k c) a.
Proof.
  induction k as [|k ih].
  - destruct c;cbn [item seed].
    + constructor. reflexivity.
    + apply elimT with a;constructor;reflexivity.
    + apply elimT with a;[|constructor;reflexivity].
      apply elimT with a;[constructor|];constructor;reflexivity.
  - apply elimT with a;[constructor;constructor;reflexivity|exact ih].
Qed.

Lemma program k c : ArrowMachine.program (ctx G) (body (item k c)).
Proof.
  exists (length G),bottom,(item k c). split;[apply GraphResult.bindings|].
  split;[exact (DLeafMachine.scope (typing k c))|reflexivity].
Qed.

Lemma least k c : Open.least k (body (item k c)).
Proof.
  induction k as [|k ih].
  - split;[intros m _;apply Open.still;now destruct c|intros;lia].
  - apply (proj2 (@Open.shift_least (ctx G) k _ (body (item k c))
      (program (S k) c) eq_refl)). exact ih.
Qed.

Lemma tail k c : Open.tail k (body (item k c))=body (seed c).
Proof.
  induction k as [|k ih];[apply (@Open.zero _ _ (program 0 c))|].
  rewrite (@Open.step_tail k (body (item (S k) c)) (body (item k c)) eq_refl). exact ih.
Qed.

Theorem charge k c :
  Open.cost k (body (item k c))=k+surcharge c /\ Open.result k (body (item k c))=out c.
Proof. unfold Open.cost,Open.result. rewrite tail. now destruct c. Qed.

Theorem public k c env ps f :
  whnf f env ps (ctx G) (body (item k c))=
    if k+surcharge c<=?f then Accept (out c) else Decline OutOfFuel.
Proof.
  rewrite (@Open.exact _ _ _ (program k c) (least k c) env ps f (BottomRawInfer.support _ _)).
  now rewrite (proj1 (charge k c)),(proj2 (charge k c)).
Qed.

Definition bill k c :=
  match k,c with 0,Bare=>0 | _,_=>BottomCompare.bill a a end.

Lemma analysis k c : BottomCost.analyze G (item k c)=(bill k c,returns a).
Proof.
  pose proof (BottomSelfBill.positive a a) as pos.
  pose proof (proj2 (BottomCompare.agrees a a) eq_refl) as same.
  induction k as [|k ih].
  - destruct c;cbn [item seed G BottomCost.analyze bind_cost nth_error
      BottomCost.apply_cost BottomCost.supplied fst snd bill];
      try rewrite same;cbn [BottomCost.apply_cost BottomCost.supplied fst snd];try rewrite same;f_equal;lia.
  - cbn [item BottomCost.analyze]. rewrite ih.
    cbn [bind_cost nth_error BottomCost.apply_cost BottomCost.supplied fst snd].
    rewrite same. unfold bill. destruct k,c;f_equal;lia.
Qed.

Theorem check_price k c env f :
  check f env [] (ctx G) (body (item k c)) (paint a)=
    if Nat.max (S (bill k c)) (Nat.max 2 (BottomCompare.bill a a))<=?f
    then Accept tt else Decline OutOfFuel.
Proof.
  rewrite BottomCheck.public,analysis. unfold BottomCheck.price,BottomCheck.decision.
  cbn [fst snd]. now rewrite (proj2 (BottomCompare.agrees a a) eq_refl).
Qed.

Definition cap := S (BottomRaw.fallback a).

Lemma covers k c : S (bill k c)<=cap.
Proof. unfold cap,BottomRaw.fallback,bill. destruct k,c;lia. Qed.

Lemma comparison k c m d : BottomRaw.price (item k c) (item m d) a<=cap.
Proof.
  destruct k as [|k];[destruct c|];cbn [item seed BottomRaw.price];
    destruct (core_alpha_eq _ _);unfold cap;lia.
Qed.

Theorem checked k c env f : cap<=f ->
  check f env [] (ctx G) (body (item k c)) (paint a)=Accept tt.
Proof.
  intro bound. rewrite check_price. pose proof (covers k c).
  unfold cap,BottomRaw.fallback in *.
  match goal with |- context[?x <=? f]=>rewrite (proj2 (Nat.leb_le x f) ltac:(lia)) end. reflexivity.
Qed.

Theorem equal k c m d env f : cap<=f ->
  check_defeq f env [] (ctx G) (body (item k c)) (body (item m d))=Accept tt.
Proof.
  intro bound. change (BottomDecision.test env G (item k c) (item m d) f=Accept tt).
  rewrite BottomDecision.public. unfold BottomDecision.forecast.
  rewrite !analysis. cbn [BottomDecision.assess fst snd].
  rewrite (proj2 (BottomCompare.agrees a a) eq_refl).
  pose proof (covers k c). pose proof (covers m d). pose proof (comparison k c m d).
  cbn [fst snd]. unfold cap,BottomRaw.fallback in *.
  match goal with |- context[?x <=? f]=>rewrite (proj2 (Nat.leb_le x f) ltac:(lia)) end. reflexivity.
Qed.
End Fixed.

(** The open check budget two and equality budget three are fixed
    when a is a leaf, even if the two least depths are unrelated. *)
Theorem concrete i k c m d env :
  check 2 env [] (ctx (G (leaf i))) (body (item (leaf i) k c)) (paint (leaf i))=Accept tt /\
  check_defeq 3 env [] (ctx (G (leaf i))) (body (item (leaf i) k c))
    (body (item (leaf i) m d))=Accept tt.
Proof.
  split;[rewrite check_price;now destruct k,c|apply equal;exact (Nat.le_refl 3)].
Qed.

Theorem gap i k m env : k<=m ->
  let a:=leaf i in
  let g:=ctx (G a) in
  let x:=body (item a k Applied) in
  let y:=body (item a m Skipped) in
  check_defeq 3 env [] g x y=Accept tt /\
  (forall f,k+2<=f -> f<m+3 ->
      whnf f env [] g x=Accept (out a Applied) /\ whnf f env [] g y=Decline OutOfFuel) /\
  (forall f,m+3<=f ->
      whnf f env [] g x=Accept (out a Applied) /\ whnf f env [] g y=Accept (out a Applied)).
Proof.
  intros le a g x y. split;[exact (proj2 (concrete i k Applied m Skipped env))|].
  unfold g,x,y. split.
  - intros f yes no. rewrite !public. cbn [surcharge]. rewrite (proj2 (Nat.leb_le _ _) yes),(proj2 (Nat.leb_gt _ _) no). split;reflexivity.
  - intros f yes. rewrite !public. cbn [surcharge]. rewrite (proj2 (Nat.leb_le (m+3) f) yes),(proj2 (Nat.leb_le (k+2) f) ltac:(lia)).
    split;reflexivity.
Qed.

Print Assumptions typing.
Print Assumptions program.
Print Assumptions least.
Print Assumptions tail.
Print Assumptions charge.
Print Assumptions public.
Print Assumptions analysis.
Print Assumptions check_price.
Print Assumptions covers.
Print Assumptions comparison.
Print Assumptions checked.
Print Assumptions equal.
Print Assumptions concrete.
Print Assumptions gap.
