(** Translate under the parameter of each eligible definition.
    The budget can depend on the source body. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker Declarations WhnfPolicy EagerPolicy.
From Joint Require PolicyCore.
From Front Require Import HeadScan HeadStep.
From Bridge Require Chronology.
From Peel Require Value Strip Lookup.
From Beta Require Batch.
Import ListNotations.
Set Implicit Arguments.
Local Unset Lia Cache.

Definition budget := expr -> nat.
Definition uniform (k:nat) : budget := fun _=>k.
Definition reduce (k:budget) y := Batch.reduce (k y) y.

Definition convert k d :=
  match d with
  | Build_declaration i [] ty (Some (ELam j b a y)) DDefinition h=>
      row i ty h (Some (ELam j b a (reduce k y)))
  | _=>d
  end.
Definition table k env := map (convert k) env.
Definition guide k env := Strip.erase (table k env).

Section Transport.
Variable limit:budget.
Lemma label d : decl_name (convert limit d)=decl_name d.
Proof.
  destruct d as [i ps ty [v|] k h];destruct ps;try reflexivity.
  destruct v,k;reflexivity.
Qed.

Lemma lookup env n :
  find_decl n (table limit env)=option_map (convert limit) (find_decl n env).
Proof.
  induction env as [|d e ih];[reflexivity|].
  change (table limit (d::e)) with (convert limit d::table limit e).
  cbn [find_decl]. rewrite label. now destruct (name_eqb _ _).
Qed.

Lemma order env n : Chronology.stamp (table limit env) n=Chronology.stamp env n.
Proof.
  unfold table. induction env as [|d e ih];[reflexivity|].
  cbn [map Chronology.stamp]. now rewrite label,length_map,ih.
Qed.

Lemma covered P d : Chronology.covered P d -> Chronology.covered P (convert limit d).
Proof.
  destruct d as [i [|l ps] ty [v|] k h];try trivial.
  destruct v,k;try trivial. intros [a [b1 c]]. split;[exact a|]. split;[exact b1|now apply Batch.uses].
Qed.
Theorem chronological env : Chronology.ordered env -> Chronology.ordered (table limit env).
Proof.
  intros ord n d hit. rewrite lookup in hit.
  destruct (find_decl n env) as [v|] eqn:get;[|discriminate].
  injection hit as <-. apply covered. eapply Chronology.transport;[|exact (ord n v get)].
  intros m [lt present]. unfold Chronology.prior,Chronology.present.
  rewrite !order,lookup. split;[exact lt|]. unfold Chronology.present in present.
  now destruct (find_decl m env).
Qed.
Corollary admitted f rs env : check_declarations f [] rs=Accept env ->
    Chronology.ordered (table limit env).
Proof. intro ok. apply chronological. exact (@Chronology.chronological f rs env ok). Qed.

End Transport.

Print Assumptions label.
Print Assumptions lookup.
Print Assumptions order.
Print Assumptions covered.
Print Assumptions chronological.
Print Assumptions admitted.
