(** Public acceptance of both let tests at every metadata depth.
    The scope and inference passes descend through metadata without
    decrementing their checker fuel. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker Declarations.
From Joint Require Import PrefixMatchAlias SeedTower BottomView BottomSelf.
From Front Require Import HeadStep.
From Live Require Metadata Twins.
From Zeta Require LetCases.
Import ListNotations.
Set Implicit Arguments.
Local Unset Lia Cache.

Lemma scope k x n : scoped n (Metadata.layers k x)=scoped n x.
Proof. induction k;[reflexivity|exact IHk]. Qed.

Lemma typecheck k x f env ps ctx ty :
  check f env ps ctx (Twins.lam (Metadata.layers k x)) ty=
  check f env ps ctx (Twins.lam x) ty.
Proof.
  induction k as [|k ih];[reflexivity|]. destruct f;exact ih.
Qed.

Lemma accepted x : Twins.accepted (Twins.lam x) <->
  scoped 1 x=true /\ check 7 [] [] empty_context (Twins.lam x) Twins.ty=Accept tt.
Proof.
  pose (v:=Twins.lam x).
  pose (first:=[entry exposed Twins.z [] Twins.ty v]).
  pose (second:=submit exposed Twins.c [] Twins.ty Twins.link).
  assert (header:admit 7 [] (submit exposed Twins.z [] Twins.ty v)=
    (_ <- require (scoped 1 x) MalformedDeclaration ;;
     _ <- check 7 [] [] empty_context v Twins.ty ;; Accept first)) by reflexivity.
  unfold Twins.accepted,Twins.batch.
  change ((next <- admit 7 [] (submit exposed Twins.z [] Twins.ty v) ;;
          check_declarations 7 next [second])=Accept (Twins.env v) /\
       check 7 (Twins.env v) [] empty_context (call Twins.c (body (ident Twins.a))) (paint Twins.b)=Accept tt
    <-> scoped 1 x=true /\ check 7 [] [] empty_context v Twins.ty=Accept tt).
  rewrite header. destruct (scoped 1 x);[|split;intros [h _];discriminate].
  destruct (check 7 [] [] empty_context v Twins.ty) as [[]| |].
  - split. exact (fun _ => conj eq_refl eq_refl). intros _. split. vm_compute. reflexivity. vm_compute. reflexivity.
  - split. intros [h _]. discriminate h. intros [_ h]. discriminate h.
  - split. intros [h _]. discriminate h. intros [_ h]. discriminate h.
Qed.

Theorem padding k x :
  Twins.accepted (Twins.lam (Metadata.layers k x)) <-> Twins.accepted (Twins.lam x).
Proof. rewrite !accepted,scope,typecheck. reflexivity. Qed.

Theorem plain k :
  Twins.accepted (Twins.lam (Metadata.layers k (LetCases.lets (EBVar 0) (EBVar 1)))).
Proof. apply padding. exact (proj1 LetCases.admitted). Qed.

Theorem twice k :
  Twins.accepted (Twins.lam (Metadata.layers k (LetCases.lets (EBVar 0) LetCases.twice))).
Proof. apply padding. exact (proj1 (proj2 LetCases.admitted)). Qed.

Print Assumptions scope.
Print Assumptions typecheck.
Print Assumptions accepted.
Print Assumptions padding.
Print Assumptions plain.
Print Assumptions twice.
