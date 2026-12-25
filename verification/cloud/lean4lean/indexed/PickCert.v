(** A forward reference to a distinct name inside the selected list
    cannot be justified by certifying the final table. The proof inspects
    the prefix in which the body was originally proposed. No primitive
    exclusion is needed for the declarative result. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker Declarations SemanticModel
  DeclarativeTyping TypingLemmas StrongTyping PatternConfluence EnvDeclTheory
  InjectivityPreservation.
From Joint Require Import Arrows LabelledProgram CallReader BottomWorld BottomView
  PrefixMatchAlias PrefixMatch PrefixMatchBridge PrefixMatchStream MotiveDeclHistory
  SeedTower ComposeData PickTable.
From Joint Require BottomAdmit BottomHistory SeedAdmit SeedDelta.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Unset Lia Cache.

Fixpoint invoke ns (w:word) (x:VExpr) :=
  match w with
  | []=>x
  | i::u=>VApp (VConst (at_name ns i) []) (invoke ns u x)
  end.
Definition fn ns a w := VLam (A a) (invoke ns w (VBVar 0)).

Lemma read_calls ns w t k x :
  read [] k t=Some x -> read [] k (calls ns w t)=Some (invoke ns w x).
Proof.
  intros eq. induction w as [|i u ih];[exact eq|].
  change (read [] k (EApp (EConst (at_name ns i) []) (calls ns u t))=Some (invoke ns (i::u) x)).
  cbn [read]. rewrite ih. reflexivity.
Qed.
Lemma read_value ns a w : read [] 0 (value ns a w)=Some (fn ns a w).
Proof.
  unfold value. cbn [read].
  rewrite BottomAdmit.read_header,(@read_calls ns w (EBVar 0) 1 (VBVar 0) eq_refl).
  reflexivity.
Qed.

Lemma pieces ns a gs : chunks (table ns a gs).
Proof. induction gs;[apply nil_ok|now apply constant_ok]. Qed.

Lemma prefix ns i : i<length ns ->
  firstn (S i) ns = firstn i ns ++ [at_name ns i].
Proof.
  unfold at_name. induction i as [|i ih] in ns|-*;destruct ns;cbn [length];intro lt;try lia.
  - reflexivity.
  - cbn [firstn nth List.app]. f_equal. apply ih. lia.
Qed.

Lemma names ns a gs : length gs<=length ns ->
  map decl_name (table ns a gs)=rev (firstn (length gs) ns).
Proof.
  induction gs as [|w gs ih];[reflexivity|]. cbn [length]. intro le.
  cbn [table map decl_name node entry exposed].
  rewrite ih,prefix,rev_app_distr by lia. reflexivity.
Qed.

Lemma unique ns a gs : length gs=length ns ->
  NoDup (map decl_name (table ns a gs)) -> separate ns.
Proof.
  intro eq. rewrite names,eq,firstn_all by lia. intro ok.
  apply NoDup_rev in ok. now rewrite rev_involutive in ok.
Qed.

Section Given.
Variables (ns:list name) (a:Arrows.tree) (gs:graph) (tr:list VDecl) (E:VEnv).
Hypothesis sep:separate ns.
Hypothesis len:length gs<=length ns.
Hypothesis state:certified (table ns a gs) tr E.
Let wf:=VEnvDeclsWF_to_VEnvWF (history state).

Lemma checked G w x : below (length gs) w ->
  VHasType E 0 (telescope G) x (A a) ->
  VHasType E 0 (telescope G) (invoke ns w x) (A a).
Proof.
  intro bounded. induction bounded as [|i w lt _ ih];intro ty;[exact ty|].
  destruct (@PickTable.lookup ns a gs i sep len lt) as [u one].
  pose proof (@SeedDelta.constant _ tr E G state (at_name ns i) exposed (D a) _ one) as head.
  unfold D in head. rewrite fork in head.
  pose proof (VHasType_app head (ih ty)) as app. now rewrite fixed in app.
Qed.

Lemma necessary G w x : below (length ns) w ->
  VExprWF E 0 (telescope G) (invoke ns w x) -> below (length gs) w.
Proof.
  intro bounded. induction bounded as [|i u small _ ih];[intro;constructor|].
  intros [T ty]. cbn [invoke] in ty.
  pose proof (BottomWorld.valid wf 0 G) as ctx.
  destruct (VHasType_app_inv wf ctx ty) as (X & Y & head & arg).
  constructor;[|exact (ih (ex_intro _ _ arg))].
  destruct (VHasType_const_inv wf ctx head) as [c [found _]].
  apply Nat.nle_gt. intro bad.
  assert (gone:find_decl (at_name ns i) (table ns a gs)=None) by (apply fresh;auto).
  apply (proj1 (all_names (proj1 (proj2 (recover state))) (at_name ns i))) in gone.
  congruence.
Qed.

Theorem abstraction w : below (length ns) w ->
  (VHasType E 0 [] (fn ns a w) (A (D a)) <-> below (length gs) w).
Proof.
  intro small. split.
  - intro ty. exact (@necessary [a] w (VBVar 0) small
      (proj2 (VHasType_lam_inv wf (BottomWorld.valid wf 0 []) ty))).
  - intro bounded. unfold D. rewrite fork.
    apply (VHasType_lam (formed wf 0 [] a)).
    apply (@checked [a] w _ bounded). apply VHasType_bvar.
    exact (@at_slot [a] 0 a eq_refl).
Qed.
End Given.

Theorem extension ns a gs tr E w : separate ns -> length gs<length ns ->
  below (length ns) w -> certified (table ns a gs) tr E ->
  (certifiable (table ns a (w::gs)) <-> below (length gs) w).
Proof.
  intros sep lt small state.
  rewrite <- (@abstraction ns a gs tr E sep ltac:(lia) state w small).
  assert (new:find_decl (at_name ns (length gs)) (table ns a gs)=None)
    by (apply fresh;auto;lia).
  exact (certificate_iff state new (BottomAdmit.read_header (D a))
    (read_value ns a w) (s:=exposed) ltac:(discriminate)).
Qed.

Theorem prefix_cert ns a gs : separate ns -> length gs<=length ns ->
  Forall (below (length ns)) gs -> (certifiable (table ns a gs) <-> valid gs).
Proof.
  intros sep len bound. induction bound as [|w gs small _ ih].
  - split;[exact (fun _=>I)|]. intro. exists [],venv_empty. apply PrefixMatchBridge.start.
  - cbn [length] in len. specialize (ih ltac:(lia)). split.
    + intro whole.
      pose proof (proj1 (@SeedAdmit.peel (table ns a gs) (at_name ns (length gs)) exposed
        (D a) (value ns a w) (realize whole))) as real.
      pose proof (proj2 (BottomHistory.validation (pieces ns a gs)) real) as prev.
      split;[|now apply ih]. destruct prev as (tr & E & state).
      exact (proj1 (@extension ns a gs tr E w sep len small state) whole).
    + intros [bounded good]. destruct (proj2 ih good) as (tr & E & state).
      exact (proj2 (@extension ns a gs tr E w sep len small state) bounded).
Qed.

Theorem cert ns a gs : length gs=length ns -> Forall (below (length ns)) gs ->
  (certifiable (table ns a gs) <-> separate ns /\ valid gs).
Proof.
  intros len bound. split.
  - intro ok.
    assert (sep:separate ns).
    { destruct (realize ok) as (tr & E & parsed & hist).
      exact (@unique ns a gs len (no_shadow (proj2 (PrefixMatch.from_history parsed hist)))). }
    split;[assumption|]. exact (proj1 (@prefix_cert ns a gs sep ltac:(lia) bound) ok).
  - intros [sep good]. exact (proj2 (@prefix_cert ns a gs sep ltac:(lia) bound) good).
Qed.

Theorem realized ns a gs : length gs=length ns -> Forall (below (length ns)) gs ->
  (realizable (table ns a gs) <-> separate ns /\ valid gs).
Proof. intros len bound. rewrite <- (BottomHistory.validation (pieces ns a gs)). now apply cert. Qed.

Print Assumptions read_calls.
Print Assumptions read_value.
Print Assumptions pieces.
Print Assumptions prefix.
Print Assumptions names.
Print Assumptions unique.
Print Assumptions checked.
Print Assumptions necessary.
Print Assumptions abstraction.
Print Assumptions extension.
Print Assumptions prefix_cert.
Print Assumptions cert.
Print Assumptions realized.
