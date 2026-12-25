(** Each head let is contracted under the outer binder. Leave a
    metadata layer for its exact local cost. The bound is a limit
    on analysis only. It may stop even at an uncontracted let. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker Declarations WhnfPolicy EagerPolicy.
From Joint Require PolicyCore.
From Front Require Import HeadScan HeadStep.
From Bridge Require Chronology.
From Peel Require Value Strip Lookup.
From Zeta Require Swap.
Import ListNotations.
Set Implicit Arguments.
Local Unset Lia Cache.

Fixpoint reduce (limit:nat) (y:expr) :=
  match limit with
  | 0=>y
  | S k=>match y with
    | ELet _ _ v b _=>EMData (reduce k (instantiate b v))
    | EMData z=>EMData (reduce k z)
    | _=>y end
  end.

Definition convert k d :=
  match d with
  | Build_declaration i [] ty (Some (ELam j b a y)) DDefinition h=>
      row i ty h (Some (ELam j b a (reduce k y)))
  | _=>d
  end.
Definition table k env := map (convert k) env.
Definition guide k env := Strip.erase (table k env).

Section Evaluation.
Variables (mode:reduction_mode) (env:environment) (ps:list name) (g:context).
Local Abbreviation local f := (PolicyCore.local mode f env ps g).

Theorem inner k y t f :
  local f (instantiate y t)=local f (instantiate (reduce k y) t).
Proof.
  induction k as [|k ih] in y,f|-*;[reflexivity|].
  destruct y;try reflexivity;destruct f as [|f];try reflexivity.
  - change (local f (instantiate (subst 1 t y3) (instantiate y2 t))=
            local f (instantiate (reduce k (instantiate y3 y2)) t)).
    rewrite <-ih. unfold instantiate. now rewrite Swap.exchange.
  - exact (ih y f).
Qed.

Theorem beta k j b a y t f :
  whnf_core_step (checker_mode mode f env ps) f env ps false g
    (EApp (ELam j b a y) t)=
  whnf_core_step (checker_mode mode f env ps) f env ps false g
    (EApp (ELam j b a (reduce k y)) t).
Proof.
  refine (eq_trans (@Value.inside mode env ps g f j b a 0 y t)
    (eq_trans _ (eq_sym (@Value.inside mode env ps g f j b a 0 (reduce k y) t)))).
  rewrite !instantiate_many_single. apply inner.
Qed.

Theorem rounds k j b a y t f m :
  run_whnf_rounds m (step mode env ps g f) (EApp (ELam j b a y) t)=
  run_whnf_rounds m (step mode env ps g f) (EApp (ELam j b a (reduce k y)) t).
Proof.
  destruct m;[reflexivity|]. cbn [run_whnf_rounds]. unfold step,whnf_round_step.
  now rewrite (@beta k j b a y t f).
Qed.
End Evaluation.

Lemma uses k P y : Chronology.uses P y -> Chronology.uses P (reduce k y).
Proof.
  induction k as [|k ihk] in y|-*;[trivial|]. destruct y;try trivial.
  - intros [_ [val body]]. apply ihk. now apply Swap.replace_uses.
  - exact (ihk y).
Qed.

Section Transport.
Variable limit:nat.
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
  destruct v,k;try trivial. intros [a [b1 c]]. split;[exact a|]. split;[exact b1|now apply uses].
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

Print Assumptions inner.
Print Assumptions beta.
Print Assumptions rounds.
Print Assumptions uses.
Print Assumptions label.
Print Assumptions lookup.
Print Assumptions order.
Print Assumptions covered.
Print Assumptions chronological.
Print Assumptions admitted.
