(** Transport through the single concrete pattern in any certified
    history with Direct. Semantic levels on the recursor and constructor
    are unrestricted in the pattern. The source typing fixes their
    lengths. Family cancellation justifies the unchecked field choice. *)
From Stdlib Require Import List Arith.
From LeanPort Require Import Syntax Checker SemanticModel DeclarativeTyping
  TypingLemmas StrongTyping PatternConfluence EnvDeclTheory Inductive.
From Joint Require Import Arrows LabelledProgram CallReader ArrowReader
  ArrowMachine Singleton Prefix ExecutableIota IndexedDecl IndexedHistory
  SafeBeta SingletonBridge PrefixMatch PrefixMatchBridge PrefixMatchStream TypedIota
  TypedIotaBridge FamilyStream IotaRun IotaRunImage IotaRunTyped WrappedRunPattern
  WrappedRunImage.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Section History.
Context {ds:environment} {tr:list VDecl} {E:VEnv}
  (formed:chunks ds) (state:certified ds tr E) (hit:entries ds Direct).
Let wf := VEnvDeclsWF_to_VEnvWF (history state).
Let inj := safe state.
Let info := recorded formed state hit.

Theorem impossible : ~ PatternParams E.
Proof. exact (obstruction (proj2 (proj2 info))). Qed.

Context {U:nat} {G:list VExpr} (ctx:VCtxWF E U G).

Lemma universes us vs M m i P T :
  VHasType E U G (VApp (partial us M m i) (cons vs P)) T ->
  exists v, us = [v] /\ vs = [].
Proof.
  intro h. destruct (VHasType_app_inv wf ctx h) as (A & B & f & a).
  destruct (VHasType_app_inv wf ctx a) as (U0 & V0 & c & _).
  destruct (VHasType_const_inv wf ctx c) as (c' & known & _ & len).
  rewrite (knowsC (proj1 info)) in known. injection known as <-.
  destruct vs; [|discriminate].
  destruct (VHasType_app_inv wf ctx f) as (U1 & V1 & f1 & _).
  destruct (VHasType_app_inv wf ctx f1) as (U2 & V2 & f2 & _).
  destruct (VHasType_app_inv wf ctx f2) as (U3 & V3 & f3 & _).
  destruct (VHasType_const_inv wf ctx f3) as (r & ok & _ & n).
  rewrite (proj1 (proj2 info)) in ok. injection ok as <-.
  destruct us as [|v [|w us]];try discriminate. now exists v.
Qed.

Theorem one e z : contract e z ->
  forall T, VHasType E U G e T -> VIsDefEq E U G e z T.
Proof.
  induction 1 as [f g a _ ih|us M m i a b _ ih|A b a|us M m i vs P];
    intros T ty.
  - exact (under_app wf inj ctx ih (fun _ h => h) ty).
  - exact (under_app wf inj ctx (fun _ h => h) ih ty).
  - exact (safe_wh_star wf inj ctx (VRTC_single (VWHR_beta G A b a)) ty).
  - destruct (universes ty) as [v [-> ->]].
    exact (proj2 (FamilyStream.computes formed state hit ctx ty)).
Qed.

Theorem preserve e z : VWHRedS E U pat G e z ->
  forall T, VHasType E U G e T -> VIsDefEq E U G e z T.
Proof.
  induction 1 as [|x y _ ih red];intros T ty;[exact ty|].
  pose proof (ih T ty) as eq.
  exact (VDF_trans eq (one (proj1 (shape E U G x y) red) (VIsDefEq_refl_r eq))).
Qed.
End History.

(** Successful admission and subsequent public reduction. The
    executable history may already contain other block kinds. Only
    Direct is used by the wrappers. *)
Theorem install ds tr A fuel recs out :
  chunks ds -> certified ds tr A ->
  admit_inductive fuel ds [family Direct] [constructor_at Direct] recs = Accept out ->
  exists E, certified out (VDInduct (projected (single Direct))::tr) E /\
    rebuild out = Some E /\ sound E /\ ~PatternParams E /\
    forall ps g d p q t ns, slots g d -> Arrows.scoped d t -> reads ps d p q ->
    exists X, read ps d (stack ns (emit p t)) = Some X /\
      forall f z, whnf f out ps g (stack ns (emit p t)) = Accept z ->
      exists Y, read ps d z = Some Y /\
        forall G, VWHRedS E (length ps) pat G X Y /\ VWHNF E (length ps) pat G Y /\
          forall T, VCtxWF E (length ps) G -> VHasType E (length ps) G X T ->
            VIsDefEq E (length ps) G X Y T.
Proof.
  intros h old ok.
  destruct (@PrefixMatchBridge.admitted (single Direct) fuel ds tr A recs out old ok)
    as (E & cert & _ & _ & rb & _ & good).
  apply Prefix.transport in ok as [_ [_ ->]].
  pose proof (block_ok (single Direct) h) as formed.
  assert (hit : entries (installed ds) Direct) by (split;reflexivity).
  exists E. split;[exact cert|]. split;[exact rb|]. split;[exact good|].
  split;[exact (impossible formed cert hit)|].
  intros ps g d p q t ns loc sc rd.
  pose proof (read_stack ns (emit_read rd sc)) as input.
  eexists. split;[exact input|]. intros f z run.
  destruct (proj1 (IotaRunImage.stack_image ds ns z loc sc rd)
    (ex_intro _ _ run)) as (u & pth & -> & _).
  pose proof (emit_read rd (label_scope_steps sc pth)) as output.
  eexists. split;[exact output|]. intro G.
  destruct (proj1 (projection loc sc rd ds E (length ps) G _ input)
    (ex_intro _ f (ex_intro _ _ (conj run output)))) as [path nf].
  split; [exact path|]. split; [exact nf|]. intros T ctx ty.
  exact (preserve formed cert hit ctx path ty).
Qed.

Print Assumptions impossible.
Print Assumptions universes.
Print Assumptions one.
Print Assumptions preserve.
Print Assumptions install.
