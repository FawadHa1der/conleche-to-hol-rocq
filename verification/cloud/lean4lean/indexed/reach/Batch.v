(** A complete one-step criterion for reachable certified inputs, and
    a batch theorem for arbitrary realizable histories relative to the
    concrete LeanPort oracle contracts at the calls' two fuel levels. *)
From Stdlib Require Import List Arith.
From LeanPort Require Import Syntax Checker Declarations SemanticModel
  DeclarativeTyping TypingLemmas EnvDeclTheory InferSoundness.
From Joint Require Import Generated PrefixMatchRead PrefixMatchReplay
  PrefixMatch PrefixMatchBridge MotiveDeclHistory.
From Grove Require SelectorPublic SelectorReplay SelectorGate SelectorLocal.
From Bridge Require Chronology.
From FibreCheck Require Origin.
From Reach Require Oracle OracleStep Gap.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Lemma singleton f env r d : admit f env r = Accept (d::env) ->
  width d = plain /\ check_declarations f env [r] = Accept (d::env).
Proof.
  intro h. destruct (SelectorPublic.one h) as (x&eq&w). injection eq as ->.
  split; [assumption|]. cbn [check_declarations]. now rewrite h.
Qed.

Lemma extension f env tr E r d t :
  scan env = Some tr -> VEnvDeclsWF tr E ->
  admit f env r = Accept (d::env) -> read_plain d = Some t ->
  (SelectorLocal.obligation E t <-> realizable (d::env)).
Proof.
  intros p hist add row. destruct (singleton add) as [wd run].
  assert (q : scan (d::env) = Some (t::tr)).
  { cbn [scan]. now rewrite wd,row,p. }
  split.
  - intro ok. destruct (@Chronology.admission f env r _ add) as (e&eq&new&_).
    injection eq as ->.
    pose proof (proj1 (all_names (proj2 (from_history p hist)) _ ) new) as free.
    destruct (SelectorReplay.fresh_install row free) as (F&installed).
    destruct (proj1 (SelectorLocal.row (SelectorLocal.readable row) installed) ok) as [step _].
    exists (t::tr),F. exact (conj q (VEnvDeclsWF_decl step hist)).
  - intros (us&F&read&h). rewrite q in read. injection read as <-.
    inversion h as [|A F' v ts step old]; subst.
    rewrite (PrefixMatchReplay.unique old hist) in step.
    destruct t; try (inversion step; subst; assumption).
    all: pose proof (SelectorLocal.readable row) as rec; contradiction.
Qed.

Lemma first f env r rs out ts : check_declarations f env (r::rs) = Accept out ->
  scan out = Some ts ->
  exists d t, admit f env r = Accept (d::env) /\ read_plain d = Some t /\
    check_declarations f (d::env) rs = Accept out.
Proof.
  cbn [check_declarations]. intros run q. apply accepted_bind in run as (next&add&run).
  destruct (SelectorPublic.rows run) as (ds&->&_&ws).
  destruct (@SelectorReplay.previous next ds ws ts q) as (vs&scanD&_).
  destruct (SelectorPublic.one add) as (d&->&wd).
  cbn [scan] in scanD. rewrite wd in scanD.
  destruct (read_plain d) as [t|] eqn:row; [|discriminate].
  exists d,t. auto.
Qed.

Definition single := forall f env tr E r d t,
  Origin.reachable env -> certified env tr E ->
  admit f env r = Accept (d::env) -> read_plain d = Some t ->
  SelectorLocal.obligation E t.

Lemma lift_single : single -> forall f rs env tr E out ts,
  Origin.reachable env -> certified env tr E ->
  check_declarations f env rs = Accept out -> scan out = Some ts -> realizable out.
Proof.
  intros law f rs. induction rs as [|r rs ih]; intros env tr E out ts path st run q.
  - injection run as <-. exists tr,E. exact (conj (parsed st) (history st)).
  - destruct (first run q) as (d&t&add&row&rest).
    pose proof (proj2 (singleton add)) as go.
    destruct (proj1 (extension (parsed st) (history st) add row)
      (law _ _ _ _ _ _ _ path st add row)) as (us&A&p&hist).
    exact (ih _ _ _ _ _ (Origin.ordinary path go)
      (proj1 (SelectorPublic.public st go p hist)) rest q).
Qed.

Theorem exact : Gap.preserves <-> single.
Proof.
  split.
  - intros law f env tr E r d t path st add row.
    destruct (singleton add) as [wd run].
    apply (proj2 (extension (parsed st) (history st) add row)).
    apply (law _ _ _ _ _ _ [t] path st run).
    change (scan [d] = Some [t]). cbn [scan]. now rewrite wd,row.
  - intros law env tr E f rs out extra path st run read.
    destruct (SelectorLocal.residual st run read) as (_&q&_).
    exact (lift_single law path st run q).
Qed.

Definition two_levels f env E ps :=
  MethodsSound E ps (checker (Nat.pred f) env ps) /\
  MethodsSound E ps (checker f env ps).

Fixpoint contracts f env rs :=
  match rs with
  | [] => True
  | r::tail => forall d, admit f env r = Accept (d::env) ->
      (forall E, rebuild env = Some E -> two_levels f env E (decl_params d)) /\
      contracts f (d::env) tail
  end.

Theorem batch f rs env out ts :
  realizable env -> check_declarations f env rs = Accept out ->
  scan out = Some ts -> contracts f env rs -> realizable out.
Proof.
  induction rs as [|r rs ih] in env|-*; intros hist run read ok.
  - injection run as <-. exact hist.
  - destruct (first run read) as (d&t&add&row&rest).
    destruct hist as (tr&E&p&wf). destruct (from_history p wf) as [built rel].
    destruct (ok d add) as [now later]. destruct (now E built) as [inner outer].
    pose proof (Oracle.bridge rel (VEnvDeclsWF_to_VEnvWF wf)) as bridge.
    pose proof (OracleStep.one_at bridge inner outer add row) as valid.
    exact (ih _ (proj1 (extension p wf add row) valid) rest read later).
Qed.

Theorem certified_batch f rs env tr E out extra :
  certified env tr E -> check_declarations f env rs = Accept out ->
  scan (firstn (length rs) out) = Some extra ->
  contracts f env rs -> certifiable out.
Proof.
  intros st run read ok. destruct (SelectorLocal.residual st run read) as (_&q&_).
  apply (proj2 (proj1 (SelectorGate.batch st run))).
  exact (batch (realize (ex_intro _ tr (ex_intro _ E st))) run q ok).
Qed.

Print Assumptions singleton.
Print Assumptions extension.
Print Assumptions first.
Print Assumptions lift_single.
Print Assumptions exact.
Print Assumptions batch.
Print Assumptions certified_batch.
