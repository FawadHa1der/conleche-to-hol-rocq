From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax SemanticModel DeclarativeTyping TypingLemmas
  PatternConfluence EnvDeclTheory InjectivityPreservation.
From Joint Require Import StratClosed Elimination ErasedRank GenericRank Spectrum
  Unbounded CollapseTest Pullback PullTrace TwoBound SparseGraph SparseUniverse
  SparseEval SparseSound SparseCast SparseHistory SparseSpectrum.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Unset Lia Cache.
From Joint Require Import PrefixMatchReplay HighObserver.
From Grove Require Import SelectorPull.
From LeanPort Require Import Checker Declarations.
From Joint Require Import Universal PureMoreTrace Generated PrefixMatchRead PrefixMatchBridge.
From Joint Require CallReader LimitGate.
From Grove Require Import SelectorMore.

(** The public reader accepts only ordinary kinds at a single row.
    A primitive can be installed by admit but fails this reader. *)
Lemma ordinary e d : read_plain e = Some d ->
  no_fresh_equations d=true /\ (forall E,Scheduled E d).
Proof.
  unfold read_plain. destruct (LimitGate.signature e) eqn:s; [|discriminate].
  destruct (decl_kind_of e), (decl_value e); try discriminate;
    try (destruct (CallReader.read (decl_params e) 0 e0); [|discriminate]);
    injection 1 as <-; (split;[reflexivity|intro;exact I]).
Qed.

Lemma one f env r out : admit f env r=Accept out ->
  exists d,out=d::env /\ width d=plain.
Proof.
  destruct r;cbn [admit];try discriminate.
  - destruct b;[discriminate|]. destruct (name_mem _ _);[discriminate|].
    unfold checked_constant. intro h.
    apply accepted_bind in h as (x&_&h). apply accepted_bind in h as (y&_&h).
    injection h as <-. eexists;split;reflexivity.
  - destruct i;try discriminate. intro h. apply accepted_bind in h as (x&_&h).
    apply accepted_bind in h as (y&_&h). apply accepted_bind in h as (z&_&h).
    apply accepted_bind in h as (p&_&h). injection h as <-.
    eexists;split;[reflexivity|destruct p;reflexivity].
  - destruct (name_mem _ _);[discriminate|]. intro h.
    apply accepted_bind in h as (x&_&h). apply accepted_bind in h as (y&_&h).
    unfold checked_constant in h.
    apply accepted_bind in h as (k&_&h). apply accepted_bind in h as (other&_&h).
    injection h as <-. eexists;split;reflexivity.
  - destruct b;[discriminate|]. destruct (name_mem _ _);[discriminate|].
    unfold checked_constant. intro h.
    apply accepted_bind in h as (x&_&h). apply accepted_bind in h as (y&_&h).
    injection h as <-. eexists;split;reflexivity.
Qed.

Lemma rows f env rs out : check_declarations f env rs=Accept out ->
  exists ds,out=ds++env /\ length ds=length rs /\ Forall (fun d=>width d=plain) ds.
Proof.
  induction rs as [|r rs ih] in env|-*.
  - injection 1 as <-. exists []. repeat split;constructor.
  - cbn [check_declarations]. intro h. apply accepted_bind in h as (next&a&h).
    destruct (one a) as (d&->&wd). destruct (ih _ h) as (ds&->&n&ws).
    exists (ds++[d]). rewrite <- app_assoc,length_app,n. split;[reflexivity|].
    split;[cbn;lia|]. apply Forall_app. split;[assumption|constructor;[assumption|constructor]].
Qed.

Lemma trace env tr E : scan env=Some tr -> VEnvDeclsWF tr E ->
  forall ds ts F,Forall (fun d=>width d=plain) ds -> scan (ds++env)=Some ts ->
  VEnvDeclsWF ts F -> exists extra, ts=extra++tr /\ length extra=length ds /\
    extends E extra F /\ (DefEqInjectivity E -> DefEqInjectivity F).
Proof.
  intros parsed old ds ts F ws. induction ws as [|d ds wd ws ih] in ts,F|-*;intros p hist.
  - cbn in p. rewrite parsed in p. injection p as <-.
    pose proof (PrefixMatchReplay.unique old hist). subst F.
    exists []. split;[reflexivity|]. split;[reflexivity|]. split;[exact (SelectorMore.start E)|auto].
  - change (width d=plain) in wd. change (scan (d::(ds++env))=Some ts) in p. cbn [scan] in p. rewrite wd in p.
    destruct (read_plain d) as [v|] eqn:read;[|discriminate].
    destruct (scan (ds++env)) as [vs|] eqn:prev;[|discriminate].
    injection p as <-. inversion hist as [|A F' head tail step prior];subst.
    destruct (ih vs A eq_refl prior) as (extra&->&n&ext&safe).
    destruct (ordinary read) as [good plan].
    exists (v::extra). split;[reflexivity|]. split;[cbn;lia|].
    split;[exact (more ext step (@no_fresh_ok A v good))|].
    intro inj. exact (scheduled_declaration (VEnvDeclsWF_to_VEnvWF prior)
      (safe inj) step (plan A)).
Qed.

Print Assumptions ordinary.
Print Assumptions one.
Print Assumptions rows.
Print Assumptions trace.

From Joint Require Import EliminationWitness.

Theorem zero F : VEnvWF F -> DefEqInjectivity F -> ~collapsed F /\
  forall U u,vlevel_wf U u -> (equal_selectors F U u <-> ceiling u=Some 0).
Proof.
  intros wf inj.
  assert (no:~at_number F 1).
  { intro h. exact (@witness_forbidden F 0 wf inj (positive_witness wf h)). }
  assert (proper:~collapsed F) by (intro h;exact (no (two_high wf h 1))).
  split;[exact proper|]. intros U u wu. rewrite (selector_spectrum wf wu).
  destruct (ceiling u) as [[|k]|].
  - split;[reflexivity|intro;exact (at_zero wf)].
  - split;[intro h;exfalso;exact (no (@downward F (S k) 1 wf ltac:(lia) h))|discriminate].
  - intuition discriminate.
Qed.

(** Arbitrary ordinary submissions on any certified history. Keep the
    successful public run, exact reader and declarative check separate. *)
Theorem public f env tr E rs out ts F : certified env tr E ->
  check_declarations f env rs=Accept out -> scan out=Some ts -> VEnvDeclsWF ts F ->
  certified out ts F /\ ~collapsed F /\
  (forall U u,vlevel_wf U u -> (equal_selectors F U u <-> ceiling u=Some 0)) /\
  (exists extra,ts=extra++tr /\ length extra=length rs /\ extends E extra F).
Proof.
  intros start run read valid.
  destruct (rows run) as (ds&->&size&ws).
  destruct (@trace _ _ _ (parsed start) (history start) _ _ _ ws read valid)
    as (extra&eq&n&ext&keep).
  pose proof (keep (safe start)) as inj.
  destruct (zero (VEnvDeclsWF_to_VEnvWF valid) inj) as [no spec].
  split;[constructor;assumption|]. split;[assumption|]. split;[assumption|].
  exists extra. rewrite size in n. auto.
Qed.

Print Assumptions zero.
Print Assumptions public.
