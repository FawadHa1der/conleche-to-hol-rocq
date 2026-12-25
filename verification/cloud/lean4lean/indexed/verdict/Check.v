(** Public checking and inference only see the lower branch of the
    declarative decision procedure. Neither depends on the ambient
    executable table on this syntax. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker SemanticModel DeclarativeTyping TypingLemmas
  PatternConfluence EnvDeclTheory.
From Joint Require Import Arrows LabelledProgram BottomWorld BottomView Spectrum AtomCost.
From Joint Require DLeafDecide DLeafSimple BottomCheck BottomCost BottomInfer BottomProgram.
From Canopy Require Machine Under Cases.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Unset Lia Cache.

Definition check_cost G t T:=BottomCheck.price (BottomCost.analyze G t) T.
Definition infer_cost G t:=S (fst (BottomCost.analyze G t)).
Definition accepts env G t T:=exists f,check f env [] (ctx G) (body t) (paint T)=Accept tt.
Definition inferred env G t:=exists f X,infer f env [] (ctx G) (body t)=Accept X.

Theorem price env G t T f :
  check f env [] (ctx G) (body t) (paint T)=Accept tt <->
  check_cost G t T<=f /\ Cases.check false G t T=true.
Proof.
  rewrite BottomCheck.accepted. unfold check_cost,Cases.check.
  destruct (DLeafDecide.synth bit G t);[destruct (DLeafDecide.eq_formula _ _)|];intuition congruence.
Qed.

Theorem synth env G t f :
  (exists X,infer f env [] (ctx G) (body t)=Accept X) <->
  infer_cost G t<=f /\ DLeafDecide.synth bit G t<>None.
Proof.
  rewrite BottomInfer.public,<-BottomCost.source. unfold infer_cost.
  destruct (BottomCost.analyze G t) as [k [a|r]];cbn [meaning fst snd BottomCost.outcome];
    destruct (Nat.leb_spec (S k) f);split;try (intros [X h];discriminate);
    try (intros [n ok];exfalso;first [lia|apply ok;reflexivity]).
  - intros _. split;[assumption|discriminate].
  - intro. eexists;reflexivity.
Qed.

Theorem eventual env G t T : accepts env G t T <->
  DLeafDecide.synth bit G t=Some (DLeafSimple.classify bit T).
Proof.
  split;[intros [f h];exact (proj2 (proj1 (BottomCheck.accepted _ _ _ _ _) h))|].
  intro eq. exists (check_cost G t T). apply BottomCheck.accepted. split;[apply le_n|exact eq].
Qed.

Theorem infer_iff env G t : inferred env G t <-> DLeafDecide.synth bit G t<>None.
Proof.
  split.
  - intros [f yes]. exact (proj2 (proj1 (synth _ _ _ _) yes)).
  - intro ok. exists (infer_cost G t). apply synth. exact (conj (le_n _) ok).
Qed.

Theorem sound F env G t T U : VEnvWF F -> accepts env G t T ->
  VHasType F U (telescope G) (labelled B t) (A T).
Proof.
  intros wf yes. apply eventual in yes.
  destruct (@DLeafDecide.witness bit G t _ yes) as [X [ty same]].
  apply (@BottomProgram.sound F wf U G t T). eapply changeT;[exact ty|exact same].
Qed.

Section Correspondence.
Context {F:VEnv} {high:bool} (h:Cases.regime F high) (U:nat) (env:environment).

Theorem lower G t T f : high=false ->
  (check f env [] (ctx G) (body t) (paint T)=Accept tt <->
    check_cost G t T<=f /\ Machine.reads_at F U [] G t T).
Proof. intro lo. rewrite price,(Machine.exact h),lo. reflexivity. Qed.

Theorem lower_infer G t f : high=false ->
  ((exists X,infer f env [] (ctx G) (body t)=Accept X) <->
    infer_cost G t<=f /\ VExprWF F U (telescope G) (labelled B t)).
Proof.
  intro lo. pose proof h as low. rewrite lo in low.
  now rewrite synth,(@Under.inhabits F (proj1 h) (proj2 low) U).
Qed.

Theorem missing G t T :
  Machine.reads_at F U [] G t T /\ ~accepts env G t T <->
  at_number F 1 /\ Arrows.scoped (length G) t /\
    DLeafDecide.synth bit G t<>Some (DLeafSimple.classify bit T).
Proof.
  rewrite (Machine.exact h),eventual,<-(Cases.selector h).
  case_eq high;intro branch.
  - cbn [Cases.check]. rewrite Cases.scope. tauto.
  - unfold Cases.check. destruct (DLeafDecide.synth bit G t);
      [destruct (DLeafDecide.eq_formula _ _)|];intuition congruence.
Qed.

Theorem missing_infer G t :
  VExprWF F U (telescope G) (labelled B t) /\ ~inferred env G t <->
  at_number F 1 /\ Arrows.scoped (length G) t /\ DLeafDecide.synth bit G t=None.
Proof.
  rewrite <-(Cases.inhabits h),infer_iff,<-(Cases.selector h).
  case_eq high;intro branch;cbn [Cases.some].
  - rewrite Cases.scope. destruct (DLeafDecide.synth bit G t);intuition congruence.
  - destruct (DLeafDecide.synth bit G t);intuition congruence.
Qed.
End Correspondence.

Print Assumptions price.
Print Assumptions synth.
Print Assumptions eventual.
Print Assumptions infer_iff.
Print Assumptions sound.
Print Assumptions lower.
Print Assumptions lower_infer.
Print Assumptions missing.
Print Assumptions missing_infer.
