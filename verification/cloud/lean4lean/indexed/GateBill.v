(** The public checker visits nodes in postorder. Failed comparisons
    cut the visit short. A large delay in a later index can be hidden. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Universes Checker Declarations Inductive
  SemanticModel DeclarativeTyping TypingLemmas EnvDeclTheory.
From Joint Require Import Singleton ExecutableIota CallReader ArrowMachine
  PrefixMatchBridge PrefixMatchStream LimitDecl LimitGate TwinStep BodyChecks
  NestedCore IotaRun SwitchKey DecisionChurch SyncTyping SyncSample SyncChoice.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
From Joint Require CrossBase.
From Joint Require Import SyncFilter SyncDetect.
From Joint Require GatesMask GatesMaskTyping GatesCount ArrowReader.
From Joint Require Import GateMinors.
Import GatesMask GatesMaskTyping.

Record bill := bill_of { fuel : nat; pass : bool }.
Definition then_check x y :=
  if pass x then bill_of (Nat.max (fuel x) (fuel y)) (pass y) else x.
Definition charge k bad := bill_of (SyncDetect.cost k) (negb bad).
Definition done := bill_of 0 true.
Definition pay {A} f x (v:A) : Syntax.result A :=
  if fuel x <=? f then if pass x then Accept v else Reject TypeMismatch
  else Decline OutOfFuel.

Lemma seq_bill {A B} f x y (v:A) (w:B) :
  pay f (then_check x y) w = (_ <- pay f x v ;; pay f y w).
Proof.
  destruct x as [i [|]],y as [j b];[|unfold pay;cbn;destruct (i <=? f);reflexivity].
  unfold pay. cbn [then_check pass fuel].
  destruct (Nat.leb_spec (Nat.max i j) f),(Nat.leb_spec i f),(Nat.leb_spec j f);
    try lia;reflexivity.
Qed.

Lemma seq_ok x y : pass (then_check x y) = true <-> pass x = true /\ pass y = true.
Proof. destruct x as [i []],y as [j []];cbn;intuition congruence. Qed.

Fixpoint visit (m:nat -> bool) s a :=
  match a with
  | returner _ => done
  | fork k j b l r =>
      then_check (visit m (S s) l)
        (then_check (visit m (S s + size l) r) (charge k (m s)))
  end.

Definition ty (m:nat -> bool) s a :=
  match a with
  | returner _ => truth
  | fork k j b _ _ => target k (xorb b (m s)) j b
  end.

Lemma render m s k j b l r :
  program m s (fork k j b l r) =
  gate (index k (xorb b (m s))) (major j b)
    (program m (S s) l) (program m (S s+size l) r).
Proof. reflexivity. Qed.

Lemma leaves m s b : program m s (returner b) = output b.
Proof. destruct b;reflexivity. Qed.

Lemma typed_shape m s a : suitable (program m s a) (ty m s a).
Proof. destruct a;[rewrite leaves;apply leaf|rewrite render;apply node]. Qed.

Lemma high m a n : forall s,
  synth (6+n) (program m s a) = pay (6+n) (visit m s a) (ty m s a).
Proof.
  induction a as [b|k j b l ih r jh];intro s.
  - rewrite leaves. destruct b;reflexivity.
  - assert (ok : forall a i, synth (6+n) (program m i a) =
          pay (6+n) (visit m i a) (ty m i a) -> valid (6+n) (program m i a)).
    { intros a i eq t. rewrite eq. unfold pay. destruct (fuel (visit m i a) <=? 6+n), (pass (visit m i a));
        try discriminate. intro h. injection h as <-. apply typed_shape. }
    rewrite render, (recurse _ _ _ _ (ok _ _ (ih _)) (ok _ _ (jh _))).
    rewrite ih,jh. cbn [visit ty].
    rewrite (seq_bill _ _ _ (ty m (S s) l)),(seq_bill _ _ _ (ty m (S s+size l) r)).
    unfold verdict,pay,charge. cbn [fuel pass]. destruct b,(m s);reflexivity.
Qed.

Lemma prefix x y : 9 <= fuel x -> 9 <= fuel (then_check x y).
Proof. unfold then_check. destruct (pass x);cbn [fuel];lia. Qed.

Lemma skip x : then_check done x = x.
Proof. destruct x;reflexivity. Qed.

Lemma combine m s k l r :
  9 <= fuel (then_check (visit m (S s) l)
      (then_check (visit m (S s+size l) r) (charge k (m s)))).
Proof.
  assert (step : forall a, forall i, visit m i a = done \/ 9 <= fuel (visit m i a)).
  { induction a as [b|u v b x ih y jh];intro i;[now left|right].
    cbn [visit]. destruct (ih (S i)) as [->|p];[rewrite skip|now apply prefix].
    destruct (jh (S i+size x)) as [->|p];[|now apply prefix].
    change (9 <= SyncDetect.cost u). unfold SyncDetect.cost. lia. }
  destruct (step l (S s)) as [->|q];[rewrite skip|now apply prefix].
  destruct (step r (S s+size l)) as [->|q];[|now apply prefix].
  change (9 <= SyncDetect.cost k). unfold SyncDetect.cost. lia.
Qed.


Lemma minimum m s k j b l r : 9 <= fuel (visit m s (fork k j b l r)).
Proof. apply combine. Qed.

Theorem inference m s k j b l r f :
  let a := fork k j b l r in
  infer f ds [] empty_context (program m s a) = pay f (visit m s a) (ty m s a).
Proof.
  intro a. destruct (le_lt_dec 6 f) as [hi|lo].
  - replace f with (6+(f-6)) by lia. exact (high m a (f-6) s).
  - unfold a. rewrite render. pose proof (minimum m s k j b l r) as p.
    unfold pay. destruct (Nat.leb_spec (fuel (visit m s (fork k j b l r))) f);[lia|exact (@early (program m (S s) l) (program m (S s+size l) r) k (xorb b (m s)) j b f lo)].
Qed.

Theorem correct m a : forall s, pass (visit m s a) = true <-> agree m clean s (size a).
Proof.
  induction a as [b|k j b l ih r jh]; intro s.
  - cbn [visit size]. unfold agree. split;[intros _ i q;lia|reflexivity].
  - cbn [visit size]. rewrite !seq_ok,split_range,ih,jh.
    unfold charge,clean. cbn [pass]. destruct (m s);cbn;intuition congruence.
Qed.

Print Assumptions seq_bill.
Print Assumptions seq_ok.
Print Assumptions render.
Print Assumptions leaves.
Print Assumptions typed_shape.
Print Assumptions high.
Print Assumptions prefix.
Print Assumptions skip.
Print Assumptions combine.
Print Assumptions minimum.
Print Assumptions inference.
Print Assumptions correct.
