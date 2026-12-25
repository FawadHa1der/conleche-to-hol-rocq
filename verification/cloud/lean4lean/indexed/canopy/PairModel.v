(** A nonempty instance with the actual two Church definitions.
    Replay their scanned equations in a second declarative environment.
    No claim is made that the executable checker installed that base. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker Declarations SemanticModel DeclarativeTyping
  PatternConfluence EnvDeclTheory WhnfPolicy EagerPolicy.
From Joint Require Import Arrows Reduction LabelledProgram BottomWorld BottomView
  PrefixMatchBridge PrefixMatchReplay Elimination ErasedRank Spectrum Unbounded.
From Joint Require DLeafSimple.
From Weave Require Pair Iter.
From Weave Require Import Witness.
From Grove Require Import Forest SelectorPull.
From Grove Require Eval Admit Safe Transaction SelectorMore SelectorGate.
From Canopy Require Cases Graft Lift Machine Choice Trichotomy.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Unset Lia Cache.

Lemma separate E W v x : venv_add_induct venv_empty (Elim.decl W v)=Some E ->
  Graft.disjoint E (Eval.table x).
Proof.
  intro add. cbn in add. inversion add;subst E.
  intros n [<-|[<-|[]]];reflexivity.
Qed.

Theorem two W v x : vlevel_wf W v ->
  exists E B F ts,
    venv_add_induct venv_empty (Elim.decl W v)=Some E /\
    certified (Eval.table x) ts B /\
    VEnvDeclsWF (ts++[VDInduct (Elim.decl W v)]) F /\
    venv_ordered B F /\ stable E F v /\
    Cases.regime B false /\ Cases.regime F (negb (safe_target W v)) /\
    (forall G p,Arrows.typed (DLeafSimple.compatible bit) G p b -> Safe.answer F G p).
Proof.
  intro w. destruct (exists_addInduct (Elim.declaration_wf w)) as [E add].
  destruct (Safe.state x) as (ts&B&cert).
  destruct (proj2 (Admit.exact x (2+(Admit.peak x-5))) (le_n _)) as (out&run&_).
  rewrite (@Transaction.unique x _ out run) in run.
  destruct (proj1 (@Lift.batch _ _ _ ts B E run (parsed cert) (history cert))
    (@separate E W v x add)) as (F&_&steps&inc).
  pose proof (SelectorMore.suffix w add steps) as model.
  exists E,B,F,ts. split;[exact add|]. split;[exact cert|].
  split;[exact (SelectorGate.reassemble (Elim.step w add) steps)|].
  split;[exact inc|]. split;[exact model|]. split;[exact (Cases.certified_low cert)|].
  split;[exact (Cases.installed w add model)|].
  intros G p ty. exact (VEnvOrdered_preserve_VIsDefEq inc (proj2 (@Safe.reflects x ts B G p cert) ty)).
Qed.

Definition diverges x F a T :=
  Machine.reads_at F 0 [] [] (label (fun _:unit=>a) omega) T /\
  forall f,whnf f (Eval.table x) [] empty_context
    (ArrowReader.emit bottom (label (fun _:unit=>a) omega))=Decline OutOfFuel.

Theorem bounded x n :
  exists B F ts,certified (Eval.table x) ts B /\
    VEnvDeclsWF (ts++[VDInduct (Elim.decl 0 (StratClosed.strat_numeral (S n)))]) F /\
    ~collapsed F /\ at_number F (S n) /\ ~at_number F (S (S n)) /\
    labelled_programs F /\ ~Escape.HeadPreserves F /\
    (forall a T,~diverges x B a T /\ diverges x F a T) /\
    Safe.answer B [] id /\ Safe.answer F [] id.
Proof.
  pose proof (StratClosed.strat_numeral_wf (S n)) as w.
  destruct (two x w) as (E&B&F&ts&add&cert&hist&inc&model&low&high&results).
  assert (cut:ceiling (StratClosed.strat_numeral (S n))=Some (S n))
    by exact (proj2 (ceiling_some _ _) (vlevel_equiv_refl _)).
  destruct (proj1 (Trichotomy.middle w add model n) cut)
    as (pos&neg&all&programs&_&_&_&_&loss&_).
  assert (one:at_number F 1) by (apply (proj1 (Trichotomy.arrows w add model));exact all).
  exists B,F,ts. split;[exact cert|]. split;[exact hist|].
  split;[intro bad;apply neg;exact (TwoBound.two_high (proj1 high) bad (S (S n)))|].
  split;[assumption|]. split;[assumption|]. split;[assumption|]. split;[assumption|].
  split.
  - intros a T. unfold diverges. rewrite (Machine.omega_test low),(Machine.omega_test high).
    rewrite <-(Cases.selector low). split;[discriminate|assumption].
  - split;[exact (proj2 (@Safe.reflects x ts B [] id cert) Witness.typed)|exact (results _ _ Witness.typed)].
Qed.

Print Assumptions separate.
Print Assumptions two.
Print Assumptions bounded.
