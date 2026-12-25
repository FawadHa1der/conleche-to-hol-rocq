(** The same ordinary declarations over two different bases. Every
    masked closed payload gets the same infer/check/admission replies.
    The WHNF answer contains the full unmasked result after one batch. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker Declarations SemanticModel DeclarativeTyping
  TypingLemmas PatternConfluence EnvDeclTheory.
From Joint Require Import Arrows Reduction LabelledProgram BottomWorld BottomView
  PrefixMatchAlias PrefixMatchBridge Elimination Spectrum Unbounded.
From Joint Require BottomAdmit BottomEntry GateAdmit StratClosed.
From Grove Require Forest Eval.
From Canopy Require Machine Cases PairModel Classifier.
From Verdict Require Admission Mask Diagonal.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Unset Lia Cache.

Theorem admission n env k s T t f : Admission.fresh env k -> s<>assumption ->
  Arrows.scoped 0 t ->
  Admission.batch f env k s (Mask.wrap n t) T =
    if Nat.max (BottomAdmit.floor s T) (5+n)<=?f then Reject TypeMismatch else Decline OutOfFuel.
Proof.
  intros [free unused] val sc. rewrite Admission.one. unfold BottomAdmit.input.
  rewrite (@BottomEntry.value env k s (Mask.wrap n t) T f free val),unused.
  rewrite (GateAdmit.scope_of_read (BottomAdmit.read_body (proj2 (Mask.live n 0 t) sc))).
  change empty_context with (ctx []).
  rewrite (proj2 (Mask.public n env [] t T f)). unfold Mask.result.
  destruct (Nat.leb_spec (BottomAdmit.floor s T) f),(Nat.leb_spec (5+n) f),
    (Nat.leb_spec (Nat.max (BottomAdmit.floor s T) (5+n)) f);try lia;reflexivity.
Qed.

Lemma high F : VEnvWF F -> at_number F 1 -> Cases.regime F true.
Proof. intros wf one. exact (conj wf one). Qed.

Theorem contrast B F tr env n U t T : certified env tr B ->
  VEnvWF F -> at_number F 1 -> Arrows.scoped 0 t ->
  ~Machine.reads_at B U [] [] (Mask.wrap n t) T /\
  Machine.reads_at F U [] [] (Mask.wrap n t) T /\
  (forall f,whnf (S f) env [] empty_context (body (Mask.wrap n t))=
    whnf f env [] empty_context (body t)).
Proof.
  intros cert wf one st.
  pose proof (Cases.certified_low cert) as low.
  rewrite (@Mask.level B false n U [] t T low),(@Mask.level F true n U [] t T (high wf one)).
  rewrite <-(Cases.selector low). split;[intuition discriminate|].
  split;[exact (conj one st)|intro f;exact (@Mask.costs n env [] empty_context 0 t f
    ltac:(intros i bad;lia) st)].
Qed.

Theorem equality F n U t u T : VEnvWF F -> at_number F 1 ->
  Arrows.scoped 0 t -> Arrows.scoped 0 u ->
  VIsDefEq F U [] (labelled B (Mask.wrap n t)) (labelled B (Mask.wrap n u)) (A T).
Proof.
  intros wf one st su. exact (VDF_proofIrrel (formed wf U [] T)
    (@Cases.all F true (high wf one) U [] (Mask.wrap n t) T eq_refl (proj2 (Mask.live n 0 t) st))
    (@Cases.all F true (high wf one) U [] (Mask.wrap n u) T eq_refl (proj2 (Mask.live n 0 u) su))).
Qed.

Theorem instance x m n :
  exists L F ts,certified (Eval.table x) ts L /\
    VEnvDeclsWF (ts++[VDInduct (Elim.decl 0 (StratClosed.strat_numeral (S m)))]) F /\
    ~collapsed F /\ at_number F (S m) /\ ~at_number F (S (S m)) /\
    (forall d, Arrows.scoped 0 d -> ~Diagonal.decides F 0 (Eval.table x) [] n d) /\
    (forall t T,Arrows.scoped 0 t ->
      ~Machine.reads_at L 0 [] [] (Mask.wrap n t) T /\
      Machine.reads_at F 0 [] [] (Mask.wrap n t) T /\
      (forall f,whnf (S f) (Eval.table x) [] empty_context (body (Mask.wrap n t))=
        whnf f (Eval.table x) [] empty_context (body t))).
Proof.
  destruct (PairModel.bounded x m) as (L&F&ts&cert&hist&no&yes&stop&_).
  pose proof (VEnvDeclsWF_to_VEnvWF hist) as wf.
  pose proof (@downward F (S m) 1 wf ltac:(lia) yes) as one.
  exists L,F,ts. split;[exact cert|]. split;[exact hist|]. split;[exact no|].
  split;[exact yes|]. split;[exact stop|]. split.
  - exact (proj2 (@Diagonal.iff_rank F true (high wf one) 0 (Eval.table x) [] n) one).
  - intros t T sc. exact (@contrast L F ts _ n 0 t T cert wf one sc).
Qed.

Print Assumptions admission.
Print Assumptions high.
Print Assumptions contrast.
Print Assumptions equality.
Print Assumptions instance.
