(** A zero in the syntax is harmless whenever the named call survives.
    When the call vanishes, the direct estimate can err without bound
    in either direction. *)
From Stdlib Require Import Arith Lia.
From Grove Require Erase Eval Logical.
From Grove Require Import Forest Measure.
Set Implicit Arguments.
Local Unset Lia Cache.

Definition agrees d s:=match s with
  | Erase.active h=>h=d
  | Erase.silent _=>True
  end.

Fixpoint related n : space nat n -> space Erase.stage n -> Prop :=
  match n return space nat n -> space Erase.stage n -> Prop with
  | 0=>agrees
  | S k=>fun d s=>forall u v,related k u v -> related k (d u) (s v)
  end.

Lemma tick_ok n d s : related n d s ->
  related n (@tick nat S n d) (@tick _ Erase.bump n s).
Proof.
  induction n as [|k ih] in d,s|-*.
  - destruct s;cbn [related tick Erase.bump agrees];auto.
  - intros op u v arg. exact (ih _ _ (op u v arg)).
Qed.

Lemma iter_ok n d s u v r : related (S n) d s -> related n u v ->
  related n (repeat_fn r d u) (repeat_fn r s v).
Proof.
  intros op initial. induction r as [|r ih];[exact initial|].
  exact (op _ _ ih).
Qed.

Lemma numeral n r : related (S n)
  (@church nat S (fun _=>S) n r) (@church _ Erase.bump Erase.scale n r).
Proof.
  destruct n as [|k].
  - intros u v arg. destruct v,r;cbn [related church Erase.scale agrees] in *;auto.
  - intros d s op u v start.
    exact (@tick_ok k _ _ (@iter_ok k _ _ _ _ r op start)).
Qed.

Lemma block_ok n q : related (S n)
  (@meaning nat S (fun _=>S) n q) (@meaning _ Erase.bump Erase.scale n q).
Proof.
  induction q as [r|l il r ir] in n|-*;[apply numeral|].
  exact (il (S n) _ _ (ir n)).
Qed.

Lemma preserved x : agrees (Logical.direct x) (Erase.cost x).
Proof.
  induction x as [|q y ih];[reflexivity|]. exact (@block_ok 0 q _ _ ih).
Qed.

Theorem exact x : 1<=uses x -> Eval.depth x=Logical.direct x+3.
Proof.
  intro yes. pose proof (Erase.cases x) as steps. pose proof (preserved x) as eq.
  unfold Eval.depth. destruct (Erase.cost x) as [h|h].
  - destruct steps as [no _]. lia.
  - now rewrite (eq:h=Logical.direct x).
Qed.

(** A ground zero annihilates all its input, including its depth. *)
Fixpoint ones n:=match n with
  | 0=>base
  | S k=>push (num 1) (ones k)
  end.
Definition erase n:=push (num 0) (ones n).
Definition repeat_zero r:=push (num r) (push (num 0) base).

Lemma direct_ones n : Logical.direct (ones n)=n.
Proof.
  induction n as [|n ih];[reflexivity|].
  exact (f_equal S ih).
Qed.

Theorem over n :
  uses (erase n)=0 /\ Eval.depth (erase n)=3 /\ Logical.direct (erase n)+3=n+4.
Proof.
  split;[reflexivity|]. split;[reflexivity|].
  change (S (Logical.direct (ones n))+3=n+4). rewrite direct_ones. lia.
Qed.

Theorem under n :
  uses (repeat_zero (n+2))=0 /\ Eval.depth (repeat_zero (n+2))=n+5 /\
  Logical.direct (repeat_zero (n+2))+3=5.
Proof.
  split;[change ((n+2)*0=0);apply Nat.mul_0_r|].
  split;[|reflexivity]. destruct (n+2) as [|r] eqn:eq;[lia|].
  change (S (S r*1)+2=n+5). lia.
Qed.

Example too_high :
  Eval.depth (push (num 0) base)=3 /\ Logical.direct (push (num 0) base)+3=4.
Proof. now split. Qed.

Example too_low :
  Eval.depth (repeat_zero 3)=6 /\ Logical.direct (repeat_zero 3)+3=5.
Proof. now split. Qed.

Example silent_equal :
  uses (repeat_zero 2)=0 /\ Eval.depth (repeat_zero 2)=Logical.direct (repeat_zero 2)+3.
Proof. now split. Qed.

Print Assumptions tick_ok.
Print Assumptions iter_ok.
Print Assumptions numeral.
Print Assumptions block_ok.
Print Assumptions preserved.
Print Assumptions exact.
Print Assumptions direct_ones.
Print Assumptions over.
Print Assumptions under.
Print Assumptions too_high.
Print Assumptions too_low.
Print Assumptions silent_equal.
