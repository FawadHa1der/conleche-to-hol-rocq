(** All atoms have the original bottom interpretation. The executable
    and declarative definitions coincide by reduction with ArrowControl.
    The proofs work at any universe arity. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker SemanticModel DeclarativeTyping TypingLemmas
  SubstTheory StrongTyping PatternConfluence EnvDeclTheory InjectivityPreservation.
From Joint Require Import Arrows StratChain Universal WeakHead LabelledProgram
  CallReader ArrowReader ArrowMachine.
From Joint Require DLeafSimple DLeafDecide DLeafMachine DLeafRealize SafeBeta.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition bottom (_:nat) := EPi NameAnon BDefault (ESort LZero) (EBVar 0).
Definition B (_:nat) := strat_bottom.
Definition A a := read_tree B a.
Definition bit (_:nat) := false.
Definition telescope G := map A G.

Lemma readable ps k : reads ps k bottom B.
Proof. intro i. reflexivity. Qed.

Lemma stationary a n k : vliftN n k (A a)=A a.
Proof.
  revert n k. induction a as [i|a ia b ib];intros n k;[reflexivity|].
  change (vliftN n k (VForallE (A a) (vlift (A b))) = VForallE (A a) (vlift (A b))).
  unfold vlift. rewrite ib. cbn [vliftN]. now rewrite ia,ib.
Qed.

Lemma fork a b : A (arr a b)=VForallE (A a) (A b).
Proof.
  change (VForallE (A a) (vlift (A b)) = VForallE (A a) (A b)). unfold vlift. now rewrite stationary.
Qed.

Lemma fixed a x : vinst0 (A a) x = A a.
Proof.
  rewrite <-(vinst0_vlift (A a) x) at 2. unfold vlift. now rewrite stationary.
Qed.

Lemma same a b : DLeafSimple.compatible bit a b <-> A a=A b.
Proof.
  unfold DLeafSimple.compatible. revert b.
  induction a as [i|l il r ir];intros [j|x y];cbn [DLeafSimple.classify].
  - split;reflexivity.
  - rewrite fork. destruct x;split;discriminate.
  - rewrite fork. destruct l;split;discriminate.
  - rewrite !fork. split.
    + intro h. injection h as a b. now rewrite (proj1 (il _) a),(proj1 (ir _) b).
    + intro h. injection h as a b. now rewrite (proj2 (il _) a),(proj2 (ir _) b).
Qed.

Lemma at_slot G i a : nth_error G i=Some a -> VLookup (telescope G) i (A a).
Proof.
  revert i. induction G as [|x G ih];intros [|i] h;try discriminate.
  - injection h as ->. pose proof (VLookupZero (A a) (telescope G)) as z.
    unfold vlift in z. rewrite stationary in z. exact z.
  - pose proof (VLookupSucc (A x) (ih i h)) as z.
    unfold vlift in z. rewrite stationary in z. exact z.
Qed.

Lemma from_slot G i X : VLookup (telescope G) i X -> exists a, nth_error G i=Some a.
Proof.
  revert i X. induction G as [|x G ih];intros i X h;[inversion h|].
  change (VLookup (A x::telescope G) i X) in h.
  inversion h;subst;[now exists x|]. cbn. eapply ih;eassumption.
Qed.

Section Semantic.
Context {E:VEnv} (wf:VEnvWF E) (inj:DefEqInjectivity E).
Variable U:nat.

Lemma formed G a : VHasType E U G (A a) (VSort VLZero).
Proof. exact (tree_forms a wf (fun _ => strat_bottom_typed E U G)). Qed.

Lemma valid G : VCtxWF E U (telescope G).
Proof.
  induction G as [|a G ih];[exact I|].
  exact (vctx_cons ih (formed _ a)).
Qed.

Lemma not_sort G a u : VCtxWF E U G -> ~VIsDefEqU E U G (VSort u) (A a).
Proof.
  intros ctx eq. destruct a;exact (defeq_sort_forallE_inv inj ctx eq).
Qed.

Theorem rigid G a b : VCtxWF E U G ->
  (VIsDefEqU E U G (A a) (A b) <-> DLeafSimple.compatible bit a b).
Proof.
  rewrite same. intro ctx. split;[|intros <-;exact (ex_intro _ _ (formed G a))].
  revert G b ctx. induction a as [i|l il r ir];intros G [j|x y] ctx.
  - reflexivity.
  - rewrite fork. intro eq.
    destruct (proj1 (VIsDefEqU_forallE_inv wf inj ctx eq)) as [s clash].
    exfalso. exact (@not_sort G x VLZero ctx (ex_intro _ _ clash)).
  - rewrite fork. intro eq.
    destruct (proj1 (VIsDefEqU_forallE_inv wf inj ctx (VIsDefEqU_symm eq))) as [s clash].
    exfalso. exact (@not_sort G l VLZero ctx (ex_intro _ _ clash)).
  - rewrite !fork. intro eq.
    destruct (VIsDefEqU_forallE_inv wf inj ctx eq) as [[s dom] [t cod]].
    f_equal;[exact (il G x ctx (ex_intro _ _ dom))|].
    exact (ir _ y (vctx_cons ctx (formed G l)) (ex_intro _ _ cod)).
Qed.

End Semantic.

Print Assumptions readable.
Print Assumptions stationary.
Print Assumptions fixed.
Print Assumptions same.
Print Assumptions at_slot.
Print Assumptions from_slot.
Print Assumptions formed.
Print Assumptions valid.
Print Assumptions not_sort.
Print Assumptions rigid.
