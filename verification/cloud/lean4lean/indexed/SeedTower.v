(** A caller of length n sharing a chain of m declarations takes m*n
    continuation rounds. The depth threshold is independent of m. *)
From Stdlib Require Import List Arith Lia Bool NArith.
From LeanPort Require Import Syntax Checker Universes Declarations EagerPolicy WhnfPolicy
  SemanticModel DeclarativeTyping TypingLemmas EnvDeclTheory.
From Joint Require Import Arrows BottomWorld PrefixMatchAlias BottomView BottomSelf
  PrefixMatchBridge MotiveDeclHistory SpineInfer PolicyLink SeedGraph SeedCost.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition D b := arr b b.
Definition index i := NameNum NameAnon (N.of_nat i).
Definition exposed := definition HintOpaque.
Definition edge_at b i := link (index i) (D b) (D b).
Fixpoint tower b m :=
  match m with
  | 0=>direct (bind_head (edge_at b 0) exposed None)
  | S j=>alias (edge_at b (S j)) exposed (tower b j)
  end.
Fixpoint chain r n t :=
  match n with
  | 0=>seed t
  | S j=>call r (chain r j t)
  end.

Lemma apply_once p b m z q :
  apply_head p (tower b m) z q=enter (S (charge p)) q.
Proof. destruct m,z;reflexivity. Qed.

Lemma one_call p b m z q :
  scan p (tower b m) z q=
    quote (Nat.max (S (charge p)) (floor q)) (S m+steps q) (stop q).
Proof.
  revert p. induction m;intro p.
  - change (apply_head p (tower b 0) z q=enter (S (charge p)) q). now rewrite apply_once.
  - change (apply_head p (tower b (S m)) z (scan false (tower b m) z q)=
      quote (Nat.max (S (charge p)) (floor q)) (S (S m)+steps q) (stop q)).
    rewrite apply_once,IHm. unfold enter. cbn [steps floor stop]. f_equal.
    destruct p;cbn [charge];lia.
Qed.

Lemma product p b m n t :
  cost p (chain (tower b m) (S n) t)=
    quote (match n with 0=>S (charge p) | S _=>2 end) (S n*S m) (evaluate true t).
Proof.
  revert p. induction n as [|n ih];intro p.
  - cbn [chain cost]. rewrite one_call. destruct p;reflexivity.
  - change (scan p (tower b m) (chain (tower b m) (S n) t)
      (cost true (chain (tower b m) (S n) t))=quote 2 (S (S n)*S m) (evaluate true t)).
    rewrite one_call,ih.
    destruct p,n;reflexivity.
Qed.

Definition example b m n := chain (tower b m) n (ident b).

Theorem threshold b m n env ps g f limit :
  result_at env ps g limit f (cost false (example b m (S n)))=
    if ((match n with 0=>1 | S _=>2 end)<=?f) && (S n*S m<?limit)
    then Accept (body (ident b)) else Decline OutOfFuel.
Proof.
  unfold example. rewrite product. unfold result_at.
  destruct n,f;cbn [floor steps stop];try reflexivity.
Qed.

Lemma window : (316*316<normal_whnf_rounds) /\
  (normal_whnf_rounds<=317*316) /\ (317*316<eager_whnf_rounds).
Proof.
  split;[apply Nat.ltb_lt|split;[apply Nat.leb_le|apply Nat.ltb_lt]];
    vm_compute;reflexivity.
Qed.

Lemma square_bound m n k : n+m<=k+k -> n*m<=k*k.
Proof.
  intro room. pose proof (Nat.mul_le_mono _ _ _ _ room room) as both.
  destruct (Nat.le_ge_cases m n) as [h|h].
  - replace n with (m+(n-m)) in both |- * by lia. nia.
  - replace m with (n+(m-n)) in both |- * by lia. nia.
Qed.

(** Size here counts one declaration per alias or identity and one
    application per use of the outermost name. *)
Theorem minimum_size m n : normal_whnf_rounds<=n*m -> 633<=n+m.
Proof.
  intro hit. apply Nat.nlt_ge. intro short.
  apply (Nat.lt_irrefl (316*316)).
  eapply Nat.lt_le_trans;[exact (proj1 window)|].
  eapply Nat.le_trans;[exact hit|]. apply square_bound. exact (proj1 (Nat.lt_succ_r _ _) short).
Qed.

Theorem gap b env ps g :
  let q:=cost false (example b 315 317) in
  (forall f,result_at env ps g normal_whnf_rounds f q=Decline OutOfFuel) /\
  (forall f,result_at env ps g eager_whnf_rounds f q=
      if 2<=?f then Accept (body (ident b)) else Decline OutOfFuel).
Proof.
  destruct window as [_ [low high]]. cbv zeta. split;intro f;rewrite threshold.
  - rewrite (proj2 (Nat.ltb_ge _ _) low),andb_false_r. reflexivity.
  - rewrite (proj2 (Nat.ltb_lt _ _) high),andb_true_r. reflexivity.
Qed.

Print Assumptions apply_once.
Print Assumptions one_call.
Print Assumptions product.
Print Assumptions threshold.
Print Assumptions window.
Print Assumptions square_bound.
Print Assumptions minimum_size.
Print Assumptions gap.
