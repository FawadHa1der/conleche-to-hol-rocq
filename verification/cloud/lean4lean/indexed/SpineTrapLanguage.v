(** Public language of the two tables on the seed I_b. The modified
    table loses exactly the words containing M, even when it occurs
    only in an erased suffix. *)
From Stdlib Require Import List Arith Bool Lia NArith.
From LeanPort Require Import Syntax Checker Declarations EagerPolicy WhnfPolicy
  Primitives SemanticModel DeclarativeTyping TypingLemmas SubstTheory StrongTyping
  PatternConfluence EnvDeclTheory InjectivityPreservation.
From Joint Require Import Arrows BottomWorld BottomView BottomSelf PrefixMatchAlias
  BottomCompare BottomSelfRaw PrefixMatchBridge MotiveDeclHistory.
From Joint Require BottomAdmit BottomEntry BottomHistory BottomSelfBill BottomSelfPublic
  BottomRepair BottomCheck BottomDecision CrossBase ReferenceInfer ReferenceWhnf SpineInfer.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

From Joint Require Import SpineTrap SpineTrapWords.
From Joint Require AtomCost BottomCost SpineType SpineTrapPublic SpineTrapProbe
  SpineTrapRaw CallEqualRaw.

Definition edge b good i :=
  SpineInfer.link (symbol i) (SpineTrapProbe.takes b good i) (D b).
Definition path b good w := map (edge b good) w.
Definition clean i := match i with M=>false | _=>true end.
Definition ok good w := good || forallb clean w.

Lemma resolves b good w :
  Forall (SpineInfer.found (table b good)) (path b good w).
Proof.
  induction w as [|i w ih];constructor;[|exact ih].
  exists mode,(body (fn b good i)). apply SpineTrapProbe.hit.
Qed.

Lemma syntax b good w :
  SpineInfer.term (path b good w) (ident b)=word w b.
Proof.
  induction w as [|i w ih];[reflexivity|].
  change (EApp (EConst (symbol i) []) (SpineInfer.term (path b good w) (ident b))
    = EApp (EConst (symbol i) []) (word w b)). now rewrite ih.
Qed.

From Joint Require SpineEqual CallEqualCost.

Definition amount b good w :=
  if good || clean (last w I)
  then SpineTrapPublic.price b (ok good w)
  else 5+L b.
Definition summary b good w :=
  (amount b good w, SpineTrapPublic.verdict b (ok good w)).

Lemma last_bad w : clean (last w I)=false -> forallb clean w=false.
Proof.
  induction w as [|i w ih];[discriminate|].
  destruct w as [|j w].
  - destruct i;reflexivity || discriminate.
  - cbn [last forallb] in *.
    intro bad. rewrite (ih bad). now rewrite andb_false_r.
Qed.

Lemma cost b good i w :
  SpineInfer.cost (path b good (i::w)) [] (ident b) = summary b good (i::w).
Proof.
  pose proof (BottomSelfBill.positive (D b) (D b)) as pos.
  assert (eq : same (D b) (D b)=true) by (apply agrees;reflexivity).
  destruct (BottomSelfBill.double b) as [ne [_ [fee _]]]. fold (D b) in ne,fee.
  revert i. induction w as [|j w ih];intro i.
  - change (BottomCost.supplied (SpineTrapProbe.takes b good i) (D b)
      (1,AtomCost.returns (D b)) = summary b good [i]).
    destruct good,i;unfold summary,amount,SpineTrapPublic.price,SpineTrapPublic.verdict,
      SpineTrapProbe.takes,domain,ok,clean;cbn [BottomCost.supplied fst snd orb andb forallb last];
      try rewrite eq;try rewrite ne,fee;f_equal;lia.
  - change (BottomCost.supplied (SpineTrapProbe.takes b good i) (D b)
      (SpineInfer.cost (path b good (j::w)) [] (ident b)) =
      summary b good (i::j::w)).
    rewrite ih. unfold summary,amount,ok.
    change (last (i::j::w) I) with (last (j::w) I).
    change (forallb clean (i::j::w)) with (clean i && forallb clean (j::w)).
    pose proof (@last_bad (j::w)) as bad.
    destruct (clean (last (j::w) I)), (forallb clean (j::w));try (specialize (bad eq_refl);discriminate).
    all: destruct good,i;unfold SpineTrapPublic.price,SpineTrapPublic.verdict,
      SpineTrapProbe.takes,domain;cbn [BottomCost.supplied fst snd orb andb clean];
      try rewrite eq;try rewrite ne,fee;f_equal;lia.
Qed.

Lemma nonempty b good i w :
  let x:=word (i::w) b in let y:=body (ident b) in
  (exists f, check_defeq f (table b good) [] empty_context x y = Accept tt) <->
  ok good (i::w)=true.
Proof.
  cbv zeta. change empty_context with (ctx []).
  rewrite <- (syntax b good (i::w)).
  change (body (ident b)) with (SpineInfer.term [] (ident b)).
  setoid_rewrite (@SpineEqual.public (table b good) [] _ (ident b) [] (ident b) _
    (resolves b good (i::w)) (Forall_nil _)).
  set (p:=path b good (i::w)).
  change (SpineEqual.forecast [] p (ident b) [] (ident b)) with
    (CallEqualCost.assess (SpineInfer.term p (ident b)) (body (ident b))
      (SpineInfer.cost p [] (ident b)) (1,AtomCost.returns (D b))).
  unfold p. rewrite cost.
  setoid_rewrite CallEqualCost.accepted.
  split.
  - intros [f [_ H]]. unfold CallEqualCost.match_types,summary in H.
    destruct (ok good (i::w));[reflexivity|]. destruct H as [a [d [bad _]]];discriminate.
  - intro positive. eexists;split;[apply Nat.le_refl|].
    exists (D b),(D b). unfold summary. rewrite positive.
    split;[reflexivity|]. split;[reflexivity|apply agrees;reflexivity].
Qed.

Theorem language b good w :
  (exists f, check_defeq f (table b good) [] empty_context (word w b) (body (ident b)) = Accept tt)
  <-> ok good w=true.
Proof.
  destruct w as [|i w];[|apply nonempty].
  split;[unfold ok;destruct good;reflexivity|].
  intros _. set (n:=Nat.max (bill b b) (bill (D b) (D b))). exists (S n). cbn [word]. unfold check_defeq.
  change empty_context with (ctx []). rewrite BottomRepair.ident_type.
  pose proof (BottomSelfBill.positive (D b) (D b)). fold (D b).
  rewrite (proj2 (Nat.leb_le 2 (S n)) ltac:(unfold n;lia)). cbn [Syntax.bind].
  rewrite BottomCheck.conversion,(proj2 (agrees _ _) eq_refl).
  rewrite (proj2 (Nat.leb_le (bill (D b) (D b)) (S n)) ltac:(unfold n;lia)).
  cbn [Syntax.bind require]. rewrite SpineTrapProbe.local.
  destruct (core_alpha_eq _ _);[reflexivity|].
  rewrite (proj2 (agrees _ _) eq_refl).
  rewrite (proj2 (Nat.leb_le (bill b b) n) ltac:(unfold n;lia)). reflexivity.
Qed.

Print Assumptions resolves.
Print Assumptions syntax.
Print Assumptions last_bad.
Print Assumptions cost.
Print Assumptions nonempty.
Print Assumptions language.
