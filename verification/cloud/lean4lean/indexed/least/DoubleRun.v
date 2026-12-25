(** An application to an identity doubles the previous work plus
    one batch, while adding only one copy of a fixed program. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker SemanticModel PatternConfluence EnvDeclTheory.
From Joint Require Import Arrows WeakHead LabelledProgram ArrowReader ArrowMachine
  BottomWorld BottomView BottomSelf DLeafAlgebra.
From Joint Require BottomRawInfer DLeafSimple DLeafMachine.
From Live Require Twins.
From Beta Require Batch.
From Relay Require GraphResult.
From Least Require Model Open Compute Install RouteInstall.
From Least Require Import DoubleCheck.
Import ListNotations.
Set Implicit Arguments.
Local Unset Lia Cache.

Fixpoint batches n :=
  match n with 0=>1 | S k=>S (batches k+batches k) end.

Lemma count n : S (batches n)=2^(S n).
Proof. induction n;[reflexivity|]. rewrite Nat.pow_succ_r' ;cbn [batches]. lia. Qed.

Definition run n t:=Arrows.app (power n) t.

Lemma first t : Batch.next (body (run 0 t))=Some (body t).
Proof. reflexivity. Qed.

Lemma unfold_step n t : Batch.next (body (run (S n) t))=Some (body (run n (run n t))).
Proof. reflexivity. Qed.

Lemma scoped n t : Arrows.scoped 0 t -> Arrows.scoped 0 (run n t).
Proof.
  intro sc. split;[|assumption]. induction n;cbn [power Arrows.scoped twice ident] in *;intuition lia.
Qed.

Lemma program t : Arrows.scoped 0 t -> ArrowMachine.program empty_context (body t).
Proof. intro sc. exists 0,bottom,t. split;[intros i lt;lia|auto]. Qed.

Lemma iteration n t k : Arrows.scoped 0 t -> Open.least k (body t) ->
  Open.least (batches n+k) (body (run n t)).
Proof.
  induction n as [|n ih] in t,k|-*;intros sc least.
  - exact (proj2 (@Open.shift_least _ _ _ _ (program _ (scoped 0 t sc)) (first t)) least).
  - cbn [batches Nat.add]. rewrite <-Nat.add_assoc.
    refine (proj2 (@Open.shift_least _ _ _ _ (program _ (scoped (S n) t sc)) (unfold_step n t)) _).
    exact (ih _ _ (scoped n t sc) (ih _ _ sc least)).
Qed.

Theorem depth n : Open.least (batches n) (body (example n)).
Proof.
  rewrite <-(Nat.add_0_r (batches n)). apply iteration;[exact (Nat.lt_0_succ _)|].
  split;[intros [|k] _;reflexivity|intros;lia].
Qed.

Lemma remains n t k :
  Open.tail (batches n+k) (body (run n t))=Open.tail k (body t).
Proof.
  induction n as [|n ih] in t,k|-*.
  - exact (@Open.step_tail k _ _ (first t)).
  - cbn [batches Nat.add]. rewrite <-Nat.add_assoc,(@Open.step_tail _ _ _ (unfold_step n t)),ih,ih.
    reflexivity.
Qed.

Lemma terminal n : Open.tail (batches n) (body (example n))=body (ident Twins.a).
Proof. unfold example. change (Open.tail (batches n) (body (run n (ident Twins.a)))=body (ident Twins.a)). rewrite <-(Nat.add_0_r (batches n)),remains. reflexivity. Qed.

Theorem direct n env ps g f : whnf f env ps g (body (example n))=
  if 2^S n<=?f then Accept (body (ident Twins.a)) else Decline OutOfFuel.
Proof.
  assert (pg:ArrowMachine.program g (body (example n))).
  { exists 0,bottom,(example n). split;[intros i lt;lia|].
    split;[apply scoped;exact (Nat.lt_0_succ _)|reflexivity]. }
  rewrite (@Open.exact g _ _ pg (depth n) env ps f (BottomRawInfer.support _ _)).
  unfold Open.cost,Open.result. rewrite terminal,<-count.
  change (Open.fee (body (ident Twins.a))) with 1. rewrite Nat.add_1_r. reflexivity.
Qed.

Theorem installed n f :
  whnf f (Install.rows Twins.b (example n)) [] empty_context Least.Install.query=
  if S (2^S n)<=?f then Accept (body (ident Twins.a)) else Decline OutOfFuel.
Proof.
  rewrite (@RouteInstall.shift Twins.b (example n) f [] [] _ _
    (DoubleCheck.scope n) (direct n [] [] empty_context)).
  unfold RouteInstall.price. rewrite Nat.max_r;[reflexivity|].
  rewrite <-count. destruct n;cbn [batches];lia.
Qed.

Local Abbreviation B0 := (DLeafSimple.classify bit Twins.b).
Local Abbreviation F0 := (arrow B0 B0).

Lemma meaning n :
  exists v:Model.value F0, Model.eval bit (power n) (Model.free bit [])=@Model.pack F0 v /\
    forall x:Model.value B0, fst (snd v x) + 2 = 3*2^n + fst x.
Proof.
  induction n as [|n [v [eq cost]]].
  - eexists. split;[reflexivity|]. intros [i q]. change (S i+2=3*1+i). lia.
  - change (exists w,Model.use (Model.eval bit twice (Model.free bit []))
        (Model.eval bit (power n) (Model.free bit []))=@Model.pack F0 w /\ forall x:Model.value B0, fst (snd w x) + 2 = 3*2^S n + fst x).
    rewrite eq. eexists. split;[reflexivity|].
    intro x. change (S (S (fst (snd v (snd v x))))+2=3*2^S n + fst x).
    rewrite Nat.pow_succ_r'. specialize (cost (snd v x)) as high. specialize (cost x). lia.
Qed.

Theorem ordinary n : Model.steps bit [] (example n)+2=3*2^n.
Proof.
  destruct (meaning n) as (v&eq&cost). unfold Model.steps,example. cbn [Model.eval]. rewrite eq.
  specialize (cost (0,fun i:nat=>S i)). now rewrite Nat.add_0_r in cost.
Qed.

Fixpoint size (t:tm tree) :=
  match t with
  | var _=>1
  | lam _ b=>S (size b)
  | app f x=>S (size f + size x)
  end.

Lemma linear n : size (example n)=5+8*n.
Proof.
  assert (h:size (power n)=2+8*n).
  { induction n as [|n ih];[reflexivity|].
    change (S (7 + size (power n))=2+8*S n). lia. }
  change (S (size (power n)+2)=5+8*n). lia.
Qed.

Theorem split_cost n :
  size (example n)=5+8*n /\
  Install.charge Twins.b (example n)=2 /\
  Model.steps bit [] (example n)+2=3*2^n /\
  S (Compute.depth [] (example n))=2^S n /\
  Compute.need [] (example n)=2^S n /\
  (forall f,(exists y,whnf f (Install.rows Twins.b (example n)) [] empty_context
    Least.Install.query=Accept y) <-> S (2^S n)<=f).
Proof.
  pose proof (DoubleCheck.compatible [] n) as ty.
  assert (eq:Compute.depth [] (example n)=batches n).
  { exact (Compute.unique (proj2 (Compute.minimal ty bottom)) (depth n)). }
  rewrite (Compute.closed ty),eq,count. repeat split;try reflexivity;
    try apply linear;try apply DoubleCheck.charge;try apply ordinary.
  - intros [y run]. rewrite installed in run. destruct (Nat.leb_spec (S (2^S n)) f);[assumption|discriminate].
  - intro room. exists (body (ident Twins.a)). now rewrite installed,(proj2 (Nat.leb_le _ _) room).
Qed.

Example compute_six :
  (Model.steps bit [] (example 6), Compute.depth [] (example 6),
   Compute.need [] (example 6), Install.charge Twins.b (example 6))=(190,127,128,2).
Proof. vm_compute. reflexivity. Qed.

Print Assumptions count.
Print Assumptions first.
Print Assumptions unfold_step.
Print Assumptions scoped.
Print Assumptions program.
Print Assumptions iteration.
Print Assumptions depth.
Print Assumptions remains.
Print Assumptions terminal.
Print Assumptions direct.
Print Assumptions installed.
Print Assumptions meaning.
Print Assumptions ordinary.
Print Assumptions linear.
Print Assumptions split_cost.
Print Assumptions compute_six.
