(** A declaration with no body. In the context b:B, z:D b, the checker
    accepts z as a type. A derivation would make D b convertible to a
    single universe independent of b. Two assignments rule that out. *)
From Stdlib Require Import List Arith.
From LeanPort Require Import Syntax Checker Declarations SemanticModel
  DeclarativeTyping TypingLemmas EnvDeclTheory.
From Joint Require Import PrefixMatchRead PrefixMatch PrefixMatchAlias
  PrefixMatchReplay MotiveDeclHistory ConstantGraph GenericRank StrengthClosed.
From Joint Require Singleton HiddenGraph SparseSound.
From FibreCheck Require Origin.
From Reach Require Import Positive Probe Read Separate.
From Reach Require Switch.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Local Abbreviation sorts := HiddenGraph.sorts.
Local Abbreviation empty := HiddenGraph.empty.
Local Abbreviation eval := (ConstantGraph.denote sorts meaning).
Definition D1 := at_major (EBVar 0).
Definition type1 := EPi NameAnon BDefault Singleton.B
  (EPi NameAnon BDefault D1 (EBVar 0)).
Definition header := InputAxiom NameAnon [] type1 false.
Definition next := entry assumption NameAnon [] type1 type1 :: base.
Definition dom := observe (VBVar 0).
Definition ty := VForallE B (VForallE dom (VBVar 0)).
Definition item := VDAxiom (Build_VConstVal (Build_VConstant 0 ty) NameAnon).
Definition G := [dom;B].

Theorem run : check_declarations 12 base [header] = Accept next /\
  scan (firstn 1 next) = Some [item] /\ scan next = Some (item::trace).
Proof. repeat split; reflexivity. Qed.

Lemma path_sound x y : cast_path model 0 G x y ->
  forall s, Env sorts meaning G s -> eqv (eval s x) (eval s y).
Proof.
  induction 1; intros s hs.
  - exact (proj1 (ConstantGraph.sound HiddenGraph.hierarchy constants equations H hs)).
  - exact (eqv_trans (IHcast_path1 s hs) (IHcast_path2 s hs)).
Qed.

Definition point := app Switch.mk empty.
Definition assign x := push (push zero x) empty.

Lemma context x : El Switch.B x -> Env sorts meaning G (assign x).
Proof. intro hx. exact (conj (conj I hx) (SparseSound.empty_el _)). Qed.

Lemma inside : El Switch.B point.
Proof.
  exact (app_el (@regular_cont _ zero (regular_fixed Switch.B))
    Switch.mk_el (SparseSound.empty_el _)).
Qed.

Lemma outside : ~eval (assign empty) (vlift dom) (SparseGraph.ty atom).
Proof. exact (proj1 (zero_case (SparseGraph.ty atom))). Qed.

Lemma observed : eval (assign point) (vlift dom) (SparseGraph.ty atom).
Proof.
  exists [atom]. split.
  - intros t [<-|[]]. exact (Switch.marked empty).
  - exists [arr [] (SparseGraph.ty atom)]. split.
    { intros t [<-|[]]. split; [intros y m; contradiction|]. right. split; [apply Nat.lt_0_succ|constructor]. }
    exists [arr [] (SparseGraph.ty (SparseGraph.ty atom))]. split.
    { intros t [<-|[]]. split; [intros y h; contradiction|]. right. split; [apply Nat.lt_0_succ|constructor; constructor]. }
    split.
    { intros t [<-|[]]. split; [intros y h; contradiction|]. right. split; [apply Nat.lt_0_succ|constructor; constructor; constructor]. }
    assert (minor_ok : D (Switch.premise (SparseGraph.C (Switch.mot (sorts u4)) [arr [] (SparseGraph.ty (SparseGraph.ty atom))])) (arr [] (SparseGraph.ty atom))).
    { split; [intros y h; contradiction|]. exists []. split; [intros y h; contradiction|].
      split.
      - split; [intros y h; contradiction|]. right. split; [apply Nat.lt_0_succ|constructor; constructor; constructor].
      - eexists. split; [left; reflexivity|constructor]. }
    split; [intros t [<-|[]]; exact minor_ok|].
    split.
    + intros t [<-|[]]. left. auto.
    + split.
      * split; [left; auto|]. exists atom. split; [left; reflexivity|constructor].
      * exists []. split; [intros t h; contradiction|].
        split.
        -- exact minor_ok.
        -- exists (arr [] (SparseGraph.ty atom)). split; [left; reflexivity|constructor].
Qed.

Theorem no_sort u : ~cast_path model 0 G (vlift dom) (VSort u).
Proof.
  intro path. pose proof (path_sound path (context inside)) as pos.
  pose proof (path_sound path (context (SparseSound.empty_el _))) as neg.
  exact (outside (proj2 (neg _) (proj1 (pos _) observed))).
Qed.

Theorem invalid : ~VIsType model 0 [] ty.
Proof.
  intro h. pose proof (VEnvDeclsWF_to_VEnvWF Positive.history) as wf.
  destruct (VIsType_forallE_inv wf h) as [b rest].
  destruct (VIsType_forallE_inv wf rest) as [d [u x]].
  assert (wg : VCtxWF model 0 G) by exact (conj (conj I b) d).
  exact (@no_sort u (variable_path wf wg (VLookupZero dom [B]) x)).
Qed.

Theorem failure : Origin.reachable next /\ ~realizable next.
Proof.
  split; [exact (Origin.ordinary reachable_base (proj1 run))|].
  intros (ts&E&r&h). rewrite (proj2 (proj2 run)) in r.
  injection r as <-. inversion h as [|A E' d t step hist]; subst.
  rewrite (PrefixMatchReplay.unique hist Positive.history) in step.
  inversion step; subst. apply invalid. match goal with h:VConstantWF _ _ |- _ => exact (proj1 h) end.
Qed.

Print Assumptions run.
Print Assumptions path_sound.
Print Assumptions context.
Print Assumptions inside.
Print Assumptions outside.
Print Assumptions observed.
Print Assumptions no_sort.
Print Assumptions invalid.
Print Assumptions failure.
