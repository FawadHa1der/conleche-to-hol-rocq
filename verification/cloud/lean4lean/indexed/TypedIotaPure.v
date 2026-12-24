(** Remove all comparison premises for closed pure indices and the
    isolated Direct extension. Neither the motive nor the minor needs
    to be pure. Also give a compositional certificate for mixed traces. *)
From Stdlib Require Import List Arith.
From LeanPort Require Import Syntax Checker SemanticModel DeclarativeTyping TypingLemmas
  StrongTyping PatternConfluence EnvDeclTheory InjectivityPreservation Inductive.
From Joint Require Import WeakHead PureMoreTransport IndexedDecl IndexedHistory
  IndexedExtension IndexMismatch Singleton ExecutableIota CallReader ArrowReader
  PrefixMatch PrefixMatchBridge PrefixMatchStream RunHeadDelta ConvertSweep
  TypedIota TypedIotaExact TypedIotaBridge.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Theorem pure_call {E U v M m i p T} :
  venv_add_induct venv_empty (decl false 1 (VLParam 0)) = Some E ->
  constant_free i -> constant_free p ->
  VHasType venv_empty U [] i IndexedDecl.prop ->
  VHasType venv_empty U [] p IndexedDecl.prop ->
  VHasType E U [] (direct v M m i (VApp IndexedDecl.C p)) T ->
  VIsDefEq E U [] (direct v M m i (VApp IndexedDecl.C p)) (VApp m p) T.
Proof.
  intros add qi qp hi hp ty. assert (w : vlevel_wf 1 (VLParam 0)) by exact (le_n 1).
  pose proof (VEnvDeclsWF_to_VEnvWF (IndexedHistory.history w add)) as wf.
  pose proof (indexed_injective w add) as inj.
  destruct (IndexedHistory.signature add) as [base f].
  assert (h : have E).
  { split;[exact base|]. split;[exact f|]. apply (addInduct_iotas add). now left. }
  assert (ctx:VCtxWF E U []) by exact I.
  destruct (required wf inj h ctx ty) as (_ & _ & eq).
  destruct (IndexMismatch.index_cancel w add qp qi hp hi eq) as [S same].
  assert (ord : venv_ordered venv_empty E) by
    (split; cbn; intros; [discriminate|contradiction]).
  exact (TypedIota.field wf inj h ctx ty
    (ex_intro _ _ (VDF_symm (VEnvOrdered_preserve_VIsDefEq ord same)))).
Qed.

Inductive trace (ds:environment) (ps:list name) : expr -> expr -> Prop :=
| stop e : trace ds ps e e
| beta e z : raw e z -> trace ds ps e z
| delta e z : jump ds ps e z -> trace ds ps e z
| iota u M m i t P xs k :
    entries ds Direct -> trace ds ps t (major P) -> meet k ds ps i P = true ->
    trace ds ps (core_apps (redex u M m i t) xs) (core_apps (EApp m P) xs)
| seq e h z : trace ds ps e h -> trace ds ps h z -> trace ds ps e z.

Theorem sound ds tr E ps d e z : chunks ds -> certified ds tr E ->
  trace ds ps e z -> @preserves E ps d e z.
Proof.
  intros formed state path.
  induction path as [x|x y p|x y j|u M m i t P xs k hit _ ih ok|x y z _ a _ b].
  - intros X r. exists X. auto.
  - exact (@raw_equal ds tr E ps state d _ _ (VRTC_head p VRTC_rfl)).
  - exact (@jump_equal ds tr E ps formed state d _ _ j).
  - exact (@TypedIotaBridge.tail ds tr E ps formed state hit d u M m i t P xs k ih ok).
  - exact (RunHeadDelta.compose a b).
Qed.

Print Assumptions pure_call.
Print Assumptions sound.
