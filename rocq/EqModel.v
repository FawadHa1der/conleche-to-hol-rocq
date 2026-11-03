(** The equality basis value towers, derived from the primitive foundation.
    Source: Semantics/EqTower.lean and Model/EqTower.lean. *)
From ConLeche Require Import Primitive SetTheory CoreBridge Quotient.
Set Implicit Arguments.
Module EqValues.
Section Values.
Context {V : Type} (C : P.Ops V) (M : P.Meta V) (H : P.Laws C).
Let ST : SetTheory V := fromCore C M H.
Local Existing Instance ST.
Definition eqV u := lamV (typeU u) (fun A => lamV A (fun a => lamV A (fun b => eqv a b))).
Definition eqReflV := P.pt C M.
Definition eqMotiveSpace v A a := piV A (fun b => piV (eqv a b) (fun _ => typeU v)).
Definition eqRecV u v := lamV (typeU u) (fun A => lamV A (fun a =>
  lamV (eqMotiveSpace v A a) (fun motive =>
    lamV (app (app motive a) (P.pt C M)) (fun r =>
      lamV A (fun b => lamV (eqv a b) (fun _ => r)))))).
Definition eqRecType u v := piV (typeU u) (fun A => piV A (fun a =>
  piV (eqMotiveSpace v A a) (fun motive =>
    piV (app (app motive a) (P.pt C M)) (fun _ =>
      piV A (fun b => piV (eqv a b) (fun t => app (app motive b) t)))))).
Lemma eqMotive_apply : forall v A a motive b t,
  motive ∈ˢ eqMotiveSpace v A a -> b ∈ˢ A -> t ∈ˢ eqv a b ->
  app (app motive b) t ∈ˢ typeU v.
Proof.
  intros v A a motive b t hm hb ht.
  apply (@app_mem_piV V ST (eqv a b) (app motive b) t (fun _ => typeU v)); [|exact ht].
  exact (@app_mem_piV V ST A motive b (fun b => piV (eqv a b) (fun _ => typeU v)) hm hb).
Qed.
Lemma eqV_mem : forall u, eqV u ∈ˢ
  piV (typeU u) (fun A => piV A (fun _ => piV A (fun _ => typeU 0))).
Proof.
  intro u; unfold eqV.
  apply (@lamV_mem V ST); [intros A hA|intros; apply IsTy_piV].
  apply (@lamV_mem V ST); [intros a ha|intros; apply IsTy_piV].
  apply (@lamV_mem V ST); [intros b hb; apply eqv_mem_univ_zero|intros; apply IsTy_typeU].
Qed.
Lemma eqV_app : forall u A a b, A ∈ˢ typeU u -> a ∈ˢ A -> b ∈ˢ A ->
  app (app (app (eqV u) A) a) b = eqv a b.
Proof.
  intros u A a b hA ha hb; unfold eqV.
  rewrite (@app_lamV V ST _ _ _ hA), (@app_lamV V ST _ _ _ ha), (@app_lamV V ST _ _ _ hb).
  reflexivity.
Qed.
Lemma eqReflV_mem : forall u, eqReflV ∈ˢ
  piV (typeU u) (fun A => piV A (fun a => eqv a a)).
Proof.
  intro u; unfold eqReflV.
  apply (@Quotients.pt_mem_piV V C M H); [intros A hA|intros; apply IsTy_piV].
  apply (@Quotients.pt_mem_piV V C M H); [intros a ha; exact (@pt_mem_eqv_refl V ST a)|].
  intros; left; apply (@eqv_mem_univ_zero V ST).
Qed.
Lemma eqRecV_mem : forall u v, eqRecV u v ∈ˢ eqRecType u v.
Proof.
  intros u v; unfold eqRecV, eqRecType.
  apply (@lamV_mem V ST); [intros A hA|intros; apply IsTy_piV].
  apply (@lamV_mem V ST); [intros a ha|intros; apply IsTy_piV].
  apply (@lamV_mem V ST); [intros motive hm|intros; apply IsTy_piV].
  apply (@lamV_mem V ST); [intros r hr|intros; apply IsTy_piV].
  apply (@lamV_mem V ST); [intros b hb|intros; apply IsTy_piV].
  apply (@lamV_mem V ST).
  - intros t ht; apply mem_eqv_iff in ht as [-> <-]; exact hr.
  - intros t ht; apply (@IsTy_of_mem_typeU V ST v).
    exact (@eqMotive_apply v A a motive b t hm hb ht).
Qed.
Lemma eqRecV_app : forall u v A a motive r b t,
  A ∈ˢ typeU u -> a ∈ˢ A -> motive ∈ˢ eqMotiveSpace v A a ->
  r ∈ˢ app (app motive a) (P.pt C M) -> b ∈ˢ A -> t ∈ˢ eqv a b ->
  app (app (app (app (app (app (eqRecV u v) A) a) motive) r) b) t = r.
Proof.
  intros u v A a motive r b t hA ha hm hr hb ht; unfold eqRecV.
  rewrite (@app_lamV V ST _ _ _ hA), (@app_lamV V ST _ _ _ ha),
    (@app_lamV V ST _ _ _ hm), (@app_lamV V ST _ _ _ hr),
    (@app_lamV V ST _ _ _ hb), (@app_lamV V ST _ _ _ ht); reflexivity.
Qed.
End Values.
End EqValues.
Print Assumptions EqValues.eqRecV_mem.
Print Assumptions EqValues.eqRecV_app.
