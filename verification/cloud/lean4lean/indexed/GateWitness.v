(** Recover the deepest bad index from declaration responses alone.
    All terms here have the very same public whnf at every fuel. *)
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
From Joint Require Import GateBill GateEquality GateAdmit.

Fixpoint comb n :=
  match n with
  | 0 => returner false
  | S k => fork (5+k) 0 true (returner true) (comb k)
  end.

(** Number internal nodes from 1 at the bottom to n at the root.
    Zero denotes a clean word. *)
Fixpoint fault (m:nat -> bool) s n :=
  match n with
  | 0 => 0
  | S k =>
    match fault m (S s) k with
    | 0 => if m s then S k else 0
    | S i => S i
    end
  end.

Lemma span n : size (comb n) = n.
Proof. induction n;[reflexivity|]. cbn [comb size]. now rewrite IHn. Qed.

Lemma range m n : forall s, fault m s n <= n.
Proof.
  induction n as [|n ih]; intro s;[reflexivity|].
  specialize (ih (S s)). cbn [fault]. destruct (fault m (S s) n), (m s);lia.
Qed.

Lemma realize n p : p <= n -> exists m, fault m 0 n = p.
Proof.
  revert p. induction n as [|n ih];intros p le.
  - exists clean. cbn. lia.
  - assert (shift : forall x m a s, fault (GatesCount.put x m) (S s) a = fault m s a).
    { intros x m a. induction a;intro s;[reflexivity|]. cbn [fault]. now rewrite IHa. }
    destruct (Nat.eq_dec p (S n)) as [->|lt].
    + destruct (ih 0 (Nat.le_0_l _)) as [m hit].
      exists (GatesCount.put true m). cbn [fault]. rewrite shift,hit. reflexivity.
    + destruct (ih p ltac:(lia)) as [m hit].
      exists (GatesCount.put false m). cbn [fault]. rewrite shift,hit. now destruct p.
Qed.

Definition invoice n p :=
  match p with
  | 0 => bill_of (9+n) true
  | S i => bill_of (9+S i) false
  end.

Lemma price k bad : charge (5+k) bad = bill_of (9+S k) (negb bad).
Proof.
  unfold charge,SyncDetect.cost. replace (Nat.max 9 (5+(5+k))) with (9+S k) by lia.
  reflexivity.
Qed.

Lemma compute m n : forall s, visit m s (comb (S n)) = invoice (S n) (fault m s (S n)).
Proof.
  induction n as [|n ih]; intro s.
  - cbn [comb visit fault size]. rewrite price. destruct (m s);reflexivity.
  - change (then_check done (then_check (visit m (S s+0) (comb (S n)))
        (charge (5+S n) (m s))) = invoice (S (S n))
        (match fault m (S s) (S n) with
         | 0 => if m s then S (S n) else 0 | S i => S i end)).
    rewrite Nat.add_0_r,skip,ih,price. destruct (fault m (S s) (S n)) as [|p];[|reflexivity].
    change (bill_of (Nat.max (9+S n) (9+S (S n))) (negb (m s)) =
            invoice (S (S n)) (if m s then S (S n) else 0)).
    rewrite Nat.max_r by lia. destruct (m s);reflexivity.
Qed.

Definition answer e f :=
  Syntax.bind (admit f ds (claim e)) (fun _ => Accept tt).
Definition trace n p f := pay f (invoice n p) tt.

Theorem profile m n f : answer (program m 0 (comb (S n))) f =
    trace (S n) (fault m 0 (S n)) f.
Proof.
  unfold answer. pose proof (admission m 0 (5+n) 0 true (returner true) (comb n) f) as h.
  change (admit f ds (claim (program m 0 (comb (S n)))) =
    pay f (visit m 0 (comb (S n))) (insert (program m 0 (comb (S n))))) in h.
  rewrite h,compute. unfold trace,pay.
  destruct (fuel _ <=? f), (pass (invoice (S n) (fault m 0 (S n))));reflexivity.
Qed.

Lemma separate n p q : (forall f, trace n p f = trace n q f) -> p = q.
Proof.
  intro same. destruct p as [|p], q as [|q];[reflexivity| | |].
  - specialize (same (9+n)). unfold trace,pay in same. cbn [invoice fuel pass] in same.
    rewrite Nat.leb_refl in same. destruct (_ <=? _) in same;discriminate.
  - specialize (same (9+n)). unfold trace,pay in same. cbn [invoice fuel pass] in same.
    rewrite Nat.leb_refl in same. destruct (_ <=? _) in same;discriminate.
  - pose proof (same (9+S p)) as a. pose proof (same (9+S q)) as b.
    unfold trace,pay in a,b. cbn [invoice fuel pass] in a,b. rewrite Nat.leb_refl in a,b.
    destruct (Nat.leb_spec (9+S q) (9+S p)),(Nat.leb_spec (9+S p) (9+S q));try discriminate;lia.
Qed.

Theorem classes n :
  let xs := GatesCount.family (comb (S n)) in
  NoDup xs /\ length xs = 2^(S n) /\
  (forall e, In e xs ->
    (forall f, whnf f ds [] empty_context e = timed 3 f (output true)) /\
    (forall f d, defeq f ds [] empty_context e (output d) =
       if 5 <=? f then Accept true else Decline OutOfFuel) /\
    exists! p, p <= S n /\ forall f, answer e f = trace (S n) p f) /\
  (forall p, p <= S n -> exists e, In e xs /\ forall f, answer e f = trace (S n) p f).
Proof.
  intros xs. destruct (GatesCount.cardinality (comb (S n))) as [nd len].
  rewrite span in len. split;[exact nd|]. split;[exact len|]. split.
  - intros e mem. apply GatesCount.member in mem. destruct mem as [m <-].
    split;[intro f;rewrite GatesMask.public;reflexivity|].
    split;[intros f d;exact (GateEquality.raw m 0 (5+n) 0 true (returner true) (comb n) d f)|].
    exists (fault m 0 (S n)). split.
    + split;[apply range|apply profile].
    + intros q [_ h]. apply (@separate (S n)). intro f. rewrite <- h. symmetry. apply profile.
  - intros p le. destruct (realize le) as [m hit]. exists (program m 0 (comb (S n))).
    split;[apply GatesCount.member;now exists m|]. intro f. now rewrite profile,hit.
Qed.

Print Assumptions span.
Print Assumptions range.
Print Assumptions realize.
Print Assumptions price.
Print Assumptions compute.
Print Assumptions profile.
Print Assumptions separate.
Print Assumptions classes.
