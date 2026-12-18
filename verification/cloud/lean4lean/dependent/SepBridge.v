(** A direct bridge to ConLeche.Semantics, in arbitrary open contexts.
    Variable indices agree and level parameters use [UniverseBridge.key].
    No source constant can be typed in [venv_empty]. The constant clause
    below only completes the translation on raw, ill-typed syntax. *)
From Stdlib Require Import List Arith.PeanoNat micromega.Lia.
From LeanPort Require Import SemanticModel DeclarativeTyping TypingLemmas
  SubstTheory StrongTyping.
From ConLeche Require Import SetTheory Syntax Denotes Semantics.
From Joint Require Import UniverseBridge SepSetModel.
Import ListNotations.
Set Implicit Arguments.

Fixpoint toCon (e : VExpr) : Expr :=
  match e with
  | VBVar i => EBVar i
  | VSort u => ESort (con u)
  | VApp f x => EApp (toCon f) (toCon x)
  | VLam A b => ELam (toCon A) (toCon b)
  | VForallE A B => EForall (toCon A) (toCon B)
  | VConst _ _ => EConst NAnon []
  end.

Lemma width_wf U u : vlevel_wf U u -> width u <= U.
Proof.
  induction u; cbn [width vlevel_wf]; intros H; try solve [auto|lia].
  all: destruct H; apply Nat.max_lub; auto.
Qed.

Section Bridge.
Context {V : Type} {ST : SetTheory V}.
Variable cval : Name -> (Name -> nat) -> V.
Variable E : Env.
Variable phi : Name -> nat.
Variable U : nat.

Local Abbreviation lv := (vector phi U).
Local Abbreviation den := (interp cval E phi).
Local Abbreviation ok := (WellDenoted cval E phi).
Local Abbreviation run := (modelEval lv).

Lemma models {G e A b} : VHasTypeStrong venv_empty U G e A b ->
  forall rho, modelVal lv G rho -> run rho e ∈ˢ run rho A.
Proof.
  intros h rho H. exact (proj2 (modelEq_strong (VHasTypeStrong_refl h) H)).
Qed.

Lemma models_type {G A u b} : VHasTypeStrong venv_empty U G A (VSort u) b ->
  forall rho, modelVal lv G rho -> IsTy (run rho A).
Proof.
  intros h rho H. exact (IsTy_of_mem_typeU (models h H)).
Qed.

Theorem transfer_strong {G e A b} :
  VHasTypeStrong venv_empty U G e A b ->
  forall rho, modelVal lv G rho ->
    den rho (toCon e) = run rho e /\ ok rho (toCon e).
Proof.
  intros J. induction J as
    [G i A u lk wu ha ia
    |G l l' wl wl' eq
    |G c ci ls u hc
    |G A B f x u v wu wv ha ia hb ib hp ip hf ifn hx ix ht it
    |G A B f u v wu wv ha ia hb ib hf ifn hp ip
    |G A B u v wu wv ha ia hb ib
    |G e A ht it
    |G e A B u wu eq ha ia hb ib ht it];
    intros rho r; cbn [toCon interp modelEval WellDenoted].
  - split; [reflexivity|exact I].
  - split; [rewrite (vector_eval phi U l (width_wf U l wl)); reflexivity|exact I].
  - discriminate.
  - destruct (ifn _ r) as [ef ofn]. destruct (ix _ r) as [ex ox].
    rewrite ef, ex. split; [reflexivity|].
    split; [exact ofn|]. split; [exact ox|].
    pose proof (models hf r) as mf. pose proof (models hx r) as mx.
    cbn [modelEval] in mf.
    destruct (classic_em (isPropFibres (run rho A)
      (fun a => run (modelPush a rho) B))) as [p|p].
    + rewrite (piV_true p) in mf.
      exists true, (run rho A), (fun a => run (modelPush a rho) B).
      split; [exact mf|]. split; [exact mx|]. split; [auto|discriminate].
    + rewrite (piV_false p) in mf.
      exists false, (run rho A), (fun a => run (modelPush a rho) B).
      split; [exact mf|]. split; [exact mx|]. split; [discriminate|].
      intros _; exact (models_type ha r).
  - destruct (ia _ r) as [ea oa]. rewrite ea. split.
    + apply lamV_congr. intros x m. exact (proj1 (ifn _ (mv_cons A x r m))).
    + split; [exact oa|]. split; [exact (models_type ha r)|].
      split; [intros x m; exact (proj2 (ifn _ (mv_cons A x r m)))|].
      exists (fun x => run (modelPush x rho) B). split; intros x m.
      * change (push x rho) with (modelPush x rho). rewrite (proj1 (ifn _ (mv_cons A x r m))). exact (models hf (mv_cons A x r m)).
      * exact (models_type hb (mv_cons A x r m)).
  - destruct (ia _ r) as [ea oa]. rewrite ea. split.
    + apply piV_congr. intros x m. exact (proj1 (ib _ (mv_cons A x r m))).
    + split; [exact oa|]. split; [exact (models_type ha r)|].
      split; intros x m.
      * exact (proj2 (ib _ (mv_cons A x r m))).
      * change (push x rho) with (modelPush x rho). rewrite (proj1 (ib _ (mv_cons A x r m))). exact (models_type hb (mv_cons A x r m)).
  - exact (it _ r).
  - exact (it _ r).
Qed.
End Bridge.

Print Assumptions transfer_strong.
