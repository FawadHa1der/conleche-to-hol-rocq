(** Preservation for every active step, independently of evaluation.
    Typing constrains both arities of a dual redex. The level values
    and the selected fibre are then forced by the typed application. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker SemanticModel DeclarativeTyping
  TypingLemmas StrongTyping PatternConfluence EnvDeclTheory Inductive.
From Joint Require Import Singleton ExecutableIota CallReader ArrowReader
  PrefixMatch PrefixMatchBridge PrefixMatchStream PrefixMatchInst PrefixMatchDelta
  RunHeadDelta RunHeadReflect TypedIotaBridge NestedCore NestedStuck
  LimitDecl LimitGate TwinTyped TwinStep TwinCore WrappedRunPattern.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
From Joint Require Import JointPatterns.
From Joint Require Import JointNormal.
From LeanPort Require Import InjectivityPreservation.
From Joint Require Import LimitDependent PrefixMatchAlias PrefixMatchReplay BodyTyping
  TypedIota SafeBeta WrappedRunSound TwinHead.

Section History.
Context {ds:environment} {tr:list VDecl} {E:VEnv}
  (formed:chunks ds) (state:certified ds tr E).
Let wf := VEnvDeclsWF_to_VEnvWF (PrefixMatchBridge.history state).
Let inj := safe state.

Lemma stored n B : body ds n B ->
  exists w T, venv_constants E n = Some (Build_VConstant w T) /\
    venv_defeqs E (vdef_to_defeq (semantic n w T B)).
Proof.
  intros (c & e & found & clear_c & raw & rd).
  destruct (lookup found) as [mem ->].
  destruct (transparent_rule formed clear_c (parsed state) mem) as [v [r used]].
  destruct (concrete_body r) as (e' & b & T & val & ex & tt' & ->).
  rewrite raw in val. injection val as <-. rewrite rd in ex. injection ex as <-.
  set (v := semantic (decl_name c) (length (decl_params c)) T B).
  destruct (effects (reconstruct (PrefixMatchBridge.history state))) as [signs eqs].
  exists (length (decl_params c)),T. split.
  - apply (proj2 (signs (vdv_const v))). apply in_flat_map.
    exists (VDDef v). split; [exact used|left;reflexivity].
  - apply (proj2 (eqs _)). apply in_flat_map. exists (VDDef v).
    split; [exact used|left;reflexivity].
Qed.

Context {U:nat} {G:list VExpr} (ctx:VCtxWF E U G).

Lemma arities us vs M l r i b T : both ds ->
  VHasType E U G (VApp (binary us M l r i) (atom b vs)) T ->
  exists v w, us = [v] /\ vs = [w].
Proof.
  intros two h.
  destruct (TwinHead.recorded formed state (rec_present two)) as [base [head _]].
  destruct (VHasType_app_inv wf ctx h) as (A & B & f & a).
  destruct (VHasType_const_inv wf ctx a) as (c & known & _ & len).
  assert (one : exists w, vs = [w]).
  { destruct b.
    - change (venv_constants E nameL = Some c) in known.
      rewrite (knowsL base) in known. injection known as <-.
      destruct vs as [|w [|u vs]];try discriminate. now exists w.
    - change (venv_constants E nameR = Some c) in known.
      rewrite (knowsR base) in known. injection known as <-.
      destruct vs as [|w [|u vs]];try discriminate. now exists w. }
  destruct (VHasType_app_inv wf ctx f) as (? & ? & f1 & _).
  destruct (VHasType_app_inv wf ctx f1) as (? & ? & f2 & _).
  destruct (VHasType_app_inv wf ctx f2) as (? & ? & f3 & _).
  destruct (VHasType_app_inv wf ctx f3) as (? & ? & f4 & _).
  destruct (VHasType_const_inv wf ctx f4) as (c' & recorded & _ & count).
  rewrite head in recorded. injection recorded as <-.
  destruct us as [|v [|u us]];try discriminate. destruct one as [w e]. now exists v,w.
Qed.

Theorem one x y : move ds x y ->
  forall T, VHasType E U G x T -> VIsDefEq E U G x y T.
Proof.
  induction 1 as [f g a _ ih|f a b h _ ih|A b a|n us B df cl|
    us M m i vs P hit|us M l r i b vs two];intros T ty.
  - exact (under_app wf inj ctx ih (fun _ h => h) ty).
  - exact (under_app wf inj ctx (fun _ h => h) ih ty).
  - exact (safe_wh_star wf inj ctx (VRTC_single (VWHR_beta G A b a)) ty).
  - destruct (stored df) as (w & W & known & eq).
    destruct (VHasType_const_inv wf ctx ty) as (c & q & lv & len).
    rewrite known in q. injection q as <-.
    pose proof (@VDF_extra E U G _ us eq lv len) as step.
    change (VIsDefEq E U G (VConst n (map (vlevel_inst us) (vlevel_params w)))
      (vinstL us B) (vinstL us W)) in step.
    change (length us = w) in len. rewrite (map_vlevel_inst_params len) in step. exact (VIsDefEq_trans_l wf inj ctx ty step).
  - exact (WrappedRunSound.one formed state hit ctx (iota us M m i vs P) ty).
  - destruct (arities two ty) as (v & w & -> & ->).
    assert (eq : atom b [w] = leaf b w) by (destruct b;reflexivity).
    rewrite eq in ty |- *.
    exact (proj2 (proj2 (TwinStep.computes formed state (rec_present two) ctx ty))).
Qed.

Theorem preserve x y : VWHRedS E U (rules ds) G x y ->
  forall T, VHasType E U G x T -> VIsDefEq E U G x y T.
Proof.
  rewrite paths. induction 1 as [|a b _ ih step];intros T ty;[exact ty|].
  specialize (ih T ty). exact (VDF_trans ih (one step (VIsDefEq_refl_r ih))).
Qed.
End History.

Print Assumptions stored.
Print Assumptions arities.
Print Assumptions one.
Print Assumptions preserve.
