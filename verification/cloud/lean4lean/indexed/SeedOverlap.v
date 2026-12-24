(** The bare argument and every operator can use the very same
    declaration chain. The table is certified. The self-application
    is ill-typed, so this is a separation for raw WHNF only. *)
From Stdlib Require Import List Arith Lia Bool NArith.
From LeanPort Require Import Syntax Checker Universes Declarations EagerPolicy WhnfPolicy
  SemanticModel DeclarativeTyping TypingLemmas EnvDeclTheory.
From Joint Require Import Arrows BottomWorld PrefixMatchAlias BottomView BottomSelf
  PrefixMatchBridge MotiveDeclHistory SpineInfer PolicyLink SeedGraph SeedCost.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

From Joint Require Import SeedTower SeedInstall.
From Joint Require SeedInfer SeedImage SeedCheck BottomCompare BottomSelfBill BottomCost AtomCost BottomCheck.

Fixpoint bare b m :=
  let rhs:=match m with 0=>seed (ident (D b)) | S j=>bare b j end in
  named (index m) exposed (D (D b)) rhs.
Fixpoint wrap r n z :=
  match n with 0=>z | S j=>call r (wrap r j z) end.
Definition overlap b m n := wrap (tower b m) n (bare b m).

Lemma bare_link b m i : i<=m -> linked (table b m) 0 (bare b i).
Proof.
  induction i as [|i ih];intro le.
  - split;[exact (hit b le)|cbn;lia].
  - split;[|apply ih;lia]. destruct i;exact (hit b le).
Qed.

Theorem closed b m n : linked (table b m) 0 (overlap b m n).
Proof.
  induction n as [|n ih];[apply bare_link;lia|].
  split;[apply available;lia|exact ih].
Qed.

Lemma bare_cost b m p :
  cost p (bare b m)=quote (charge p) (S m) (evaluate false (ident (D b))).
Proof.
  revert p. induction m as [|m ih];intro p.
  - destruct p;reflexivity.
  - change (enter (charge p) (cost false (bare b m))=
      quote (charge p) (S (S m)) (evaluate false (ident (D b)))).
    rewrite ih. destruct p;reflexivity.
Qed.

Definition depth p n :=
  match n with 0=>charge p | 1=>S (charge p) | _=>2 end.
Theorem product b m n p :
  cost p (overlap b m n)=quote (depth p n) (S n*S m) (evaluate false (ident (D b))).
Proof.
  revert p. induction n as [|n ih];intro p.
  - unfold overlap. cbn [wrap]. rewrite bare_cost,Nat.mul_1_l. reflexivity.
  - change (scan p (tower b m) (overlap b m n) (cost true (overlap b m n))=
      quote (depth p (S n)) (S (S n)*S m) (evaluate false (ident (D b)))).
    rewrite one_call,ih. destruct p,n as [|[|n]];reflexivity.
Qed.

Theorem count b m n : steps (cost false (overlap b m n))=S m*S n.
Proof. rewrite product,Nat.mul_comm. reflexivity. Qed.

Theorem run b m n mode ps g f :
  whnf_method (checker_mode mode (S f) (table b m) ps) g (raw_term (overlap b m n))=
    if (depth false n<=?f) && (S n*S m<?whnf_round_limit mode)
    then Accept (body (ident (D b))) else Decline OutOfFuel.
Proof.
  rewrite (@SeedImage.method mode _ ps g 0 _ f ltac:(intros i lt;lia) (closed b m n)).
  rewrite product. reflexivity.
Qed.

Theorem split_policy b ps g :
  let e:=table b 315 in let x:=raw_term (overlap b 315 316) in
  (forall f,whnf f e ps g x=Decline OutOfFuel) /\
  (forall f,whnf_method (checker_mode EagerReduction f e ps) g x=
    if 3<=?f then Accept (body (ident (D b))) else Decline OutOfFuel).
Proof.
  intros e x. destruct window as [_ [low high]]. split;intros [|f];try reflexivity.
  - unfold x. rewrite (@SeedImage.public e ps g 0 _ f ltac:(intros i lt;lia) (closed b 315 316)).
    rewrite product. unfold result_at. cbn [steps].
    rewrite (proj2 (Nat.ltb_ge _ _) low),andb_false_r. reflexivity.
  - unfold x,e. rewrite run. change (whnf_round_limit EagerReduction) with eager_whnf_rounds.
    rewrite (proj2 (Nat.ltb_lt _ _) high),andb_true_r. reflexivity.
Qed.

Lemma bare_header b m G :
  SeedInfer.cost (bare b m) G=(0,AtomCost.returns (D (D b))).
Proof. destruct m;reflexivity. Qed.

Lemma mismatch b m n G :
  SeedInfer.cost (overlap b m (S n)) G=(5+L (D b),AtomCost.fails TypeMismatch).
Proof.
  assert (sig:signature (tower b m)=edge_at b m) by (destruct m;reflexivity).
  induction n as [|n ih].
  - change (SeedInfer.cost (call (tower b m) (bare b m)) G=
      (5+L (D b),AtomCost.fails TypeMismatch)).
    cbn [SeedInfer.cost]. rewrite bare_header,sig.
    destruct (BottomSelfBill.double (D b)) as [bad [_ [price _]]].
    change (BottomCompare.same (D b) (D (D b))=false) in bad.
    change (BottomCompare.bill (D b) (D (D b))=5+L (D b)) in price.
    cbn [edge_at dom cod BottomCost.supplied fst snd].
    rewrite bad,price. reflexivity.
  - change (SeedInfer.cost (call (tower b m) (overlap b m (S n))) G=
      (5+L (D b),AtomCost.fails TypeMismatch)).
    cbn [SeedInfer.cost]. rewrite ih. reflexivity.
Qed.

Theorem inference b m n G f :
  infer f (table b m) [] (ctx G) (raw_term (overlap b m (S n)))=
    if 6+L (D b)<=?f then Reject TypeMismatch else Decline OutOfFuel.
Proof. rewrite (@SeedInfer.inference _ _ G f _ (closed b m (S n))),mismatch. reflexivity. Qed.

Theorem never_checks b m n G ty f :
  check f (table b m) [] (ctx G) (raw_term (overlap b m (S n))) ty<>Accept tt.
Proof.
  unfold check. rewrite inference.
  destruct (sort_of _ _ _), (6+L (D b)<=?f);discriminate.
Qed.

Theorem checking b m n G c f :
  check f (table b m) [] (ctx G) (raw_term (overlap b m (S n))) (paint c)=
    if 6+L (D b)<=?f then Reject TypeMismatch else Decline OutOfFuel.
Proof.
  rewrite (@SeedInfer.checking _ _ G c f _ (closed b m (S n))),mismatch.
  unfold BottomCheck.price,BottomCheck.decision. cbn [fst snd].
  rewrite Nat.max_l by lia. reflexivity.
Qed.

Theorem untyped b m n G tr E :
  certified (table b m) tr E ->
  ~ VExprWF E 0 (telescope G) (view (overlap b m (S n))).
Proof.
  intros state wf. destruct (@SeedCheck.recover _ _ _ state G _ _ (closed b m (S n)) wf)
    as [a hit]. rewrite mismatch in hit. discriminate.
Qed.

Theorem witness :
  let b:=leaf 0 in let e:=table b 315 in let z:=overlap b 315 316 in
  check_declarations 2 [] (inputs b 315)=Accept e /\ certifiable e /\
  linked e 0 z /\ steps (cost false z)=316*317 /\
  (forall ty f,check f e [] empty_context (raw_term z) ty<>Accept tt) /\
  (forall f,whnf f e [] empty_context (raw_term z)=Decline OutOfFuel) /\
  (forall f,whnf_method (checker_mode EagerReduction f e []) empty_context (raw_term z)=
    if 3<=?f then Accept (body (ident (D b))) else Decline OutOfFuel).
Proof.
  intros b e z. split;[exact (@SeedInstall.public b 315 2 (Nat.le_refl 2))|].
  split;[exact (certified_table b 315)|]. split;[exact (closed b 315 316)|].
  split;[exact (count b 315 316)|]. split;[exact (@never_checks b 315 315 [])|].
  exact (split_policy b [] empty_context).
Qed.

Print Assumptions bare_link.
Print Assumptions closed.
Print Assumptions bare_cost.
Print Assumptions product.
Print Assumptions count.
Print Assumptions run.
Print Assumptions split_policy.
Print Assumptions bare_header.
Print Assumptions mismatch.
Print Assumptions inference.
Print Assumptions never_checks.
Print Assumptions checking.
Print Assumptions untyped.
Print Assumptions witness.
