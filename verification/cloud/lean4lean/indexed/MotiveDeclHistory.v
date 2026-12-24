(** Structural replay, well-formed histories and certification after
    one fresh value. The incoming history can be any certified history.
    No assumption on the executable checker or on the value's shape. *)
From Stdlib Require Import List Arith Bool.
From LeanPort Require Import Syntax Checker Declarations SemanticModel DeclarativeTyping
  TypingLemmas PatternConfluence EnvDeclTheory.
From Joint Require Import CallReader PrefixMatchReplay PrefixMatchRead PrefixMatch
  PrefixMatchBridge PrefixMatchAlias PrefixMatchStream PureMoreTrace.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition realizable env :=
  exists tr F, scan env = Some tr /\ VEnvDeclsWF tr F.
Definition certifiable env := exists tr F, certified env tr F.

Lemma realize env : certifiable env -> realizable env.
Proof. intros (tr & F & h). exists tr,F. exact (conj (parsed h) (history h)). Qed.

Section Entry.
Context {env:environment} {tr:list VDecl} {E:VEnv}
  (state:certified env tr E) {n:name} (free:find_decl n env = None)
  {ps:list name} {ty e:expr} {T x:VExpr}
  (rt:read ps 0 ty = Some T) (rx:read ps 0 e = Some x).
Let v := semantic n (length ps) T x.
Let wf := VEnvDeclsWF_to_VEnvWF (history state).

Lemma unused : venv_constants E n = None.
Proof. exact (proj1 (all_names (proj1 (proj2 (recover state))) n) free). Qed.

Theorem structural s :
  exists F, rebuild (entry s n ps ty e::env) = Some F /\
    corresponds (entry s n ps ty e::env) F.
Proof.
  assert (built : exists F, rebuild (entry s n ps ty e::env) = Some F).
  { unfold rebuild. rewrite (entry_scan s n rx rt (parsed state)).
    cbn [replay]. rewrite (reconstruct (history state)).
    destruct s;unfold install;cbn [result_decl constants venv_add_const_vals semantic
      vdv_const vcv_name vcv_const];unfold venv_add_const;rewrite unused;
      eexists;reflexivity. }
  destruct built as [F ok]. exact (ex_intro _ F (conj ok (rebuild_exact ok))).
Qed.

Lemma recover_body s : s <> assumption ->
  realizable (entry s n ps ty e::env) -> VHasType E (length ps) [] x T.
Proof.
  intros body (ts & F & scanned & hist).
  rewrite (entry_scan s n rx rt (parsed state)) in scanned. injection scanned as <-.
  inversion hist as [|A B d t step old];subst.
  rewrite (PrefixMatchReplay.unique old (history state)) in step.
  destruct s;[contradiction|..];inversion step;subst;assumption.
Qed.

Lemma certify_body s : VHasType E (length ps) [] x T ->
  certifiable (entry s n ps ty e::env).
Proof.
  intro typed. destruct (@entry_valid s E v wf typed unused) as [F [step ok]].
  exists (result_decl s v::tr),F. constructor.
  - exact (entry_scan s n rx rt (parsed state)).
  - exact (VEnvDeclsWF_decl step (history state)).
  - exact (scheduled_declaration wf (safe state) step ok).
Qed.

Theorem history_iff s : s <> assumption ->
  (realizable (entry s n ps ty e::env) <-> VHasType E (length ps) [] x T).
Proof.
  intro body. split;[exact (recover_body body)|].
  intro typed. apply realize. exact (certify_body s typed).
Qed.

Theorem certificate_iff s : s <> assumption ->
  (certifiable (entry s n ps ty e::env) <-> VHasType E (length ps) [] x T).
Proof.
  intro body. split;[|exact (certify_body s)].
  intro cert. exact (recover_body body (realize cert)).
Qed.

(** Changing just an opaque value leaves both observers identical. *)
Theorem erase_opaque e' x' : read ps 0 e' = Some x' ->
  let a := entry opaque n ps ty e::env in
  let b := entry opaque n ps ty e'::env in
  rebuild a = rebuild b /\ rules a = rules b.
Proof.
  intros other a b. unfold a,b,rebuild,rules.
  rewrite (entry_scan opaque n rx rt (parsed state)),
    (entry_scan opaque n other rt (parsed state)).
  cbn [replay]. rewrite (reconstruct (history state)). split;reflexivity.
Qed.
End Entry.

Print Assumptions realize.
Print Assumptions unused.
Print Assumptions structural.
Print Assumptions recover_body.
Print Assumptions certify_body.
Print Assumptions history_iff.
Print Assumptions certificate_iff.
Print Assumptions erase_opaque.
