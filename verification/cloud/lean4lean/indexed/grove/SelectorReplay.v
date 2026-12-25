(** Ordinary public submissions preserve replay whenever the result
    can be read. Even the incoming history need only replay. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax SemanticModel EnvDeclTheory Declarations.
From Joint Require Import Generated PrefixMatchReplay PrefixMatchRead PrefixMatch
  PrefixMatchBridge MotiveDeclHistory.
From Joint Require CallReader LimitGate.
From Bridge Require Chronology.
From Grove Require Import SelectorPublic SelectorGate.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Unset Lia Cache.

Lemma previous env ds : Forall (fun d=>width d=plain) ds ->
  forall ts,scan (ds++env)=Some ts ->
  exists tr,scan env=Some tr /\ (forall F,VEnvDeclsWF ts F -> exists E,VEnvDeclsWF tr E).
Proof.
  intros ws. induction ws as [|d ds wd ws ih];intros ts scanned.
  - exists ts. split;[exact scanned|intros F h;now exists F].
  - change (width d=plain) in wd.
    change (scan (d::(ds++env))=Some ts) in scanned. cbn [scan] in scanned.
    rewrite wd in scanned. destruct (read_plain d) as [v|];[|discriminate].
    destruct (scan (ds++env)) as [vs|];[|discriminate]. injection scanned as <-.
    destruct (ih vs eq_refl) as (tr&p&back). exists tr. split;[assumption|].
    intros F h. inversion h as [|A F' head tail step prior];subst. exact (back A prior).
Qed.

Theorem prefix f env rs mid ss out tr E : certified env tr E ->
  check_declarations f env rs=Accept mid -> check_declarations f mid ss=Accept out ->
  realizable out -> certifiable mid.
Proof.
  intros old run more (ts&F&p&h).
  destruct (rows more) as (ds&->&_&ws).
  destruct (@previous mid ds ws ts p) as (us&scanMid&back).
  destruct (back F h) as [A valid]. exists us,A. exact (proj1 (public old run scanMid valid)).
Qed.

Lemma fresh_install e d A : read_plain e=Some d ->
  venv_constants A (decl_name e)=None -> exists F,install A d=Some F.
Proof.
  unfold read_plain,LimitGate.signature.
  destruct (CallReader.read (decl_params e) 0 (decl_type e));[|discriminate].
  destruct (decl_kind_of e),(decl_value e);try discriminate;
    try (destruct (CallReader.read (decl_params e) 0 e0);[|discriminate]);
    injection 1 as <-;intro free;unfold install;
    cbn [constants venv_add_const_vals vdv_const vcv_name vcv_const];
    unfold venv_add_const;rewrite free;eexists;reflexivity.
Qed.

Theorem structural f env rs out E ts :
  rebuild env=Some E -> check_declarations f env rs=Accept out -> scan out=Some ts ->
  exists F,rebuild out=Some F /\ corresponds out F.
Proof.
  induction rs as [|r rs ih] in env,E|-*;intros base run read.
  - injection run as <-. exists E. exact (conj base (rebuild_exact base)).
  - cbn [check_declarations] in run. apply accepted_bind in run as (next&add&run).
    destruct (rows run) as (ds&shape&_&ws).
    pose proof read as p. rewrite shape in p.
    destruct (@previous next ds ws ts p) as (us&scanNext&_).
    destruct (one add) as (d&->&wd).
    destruct (@Chronology.admission f env r _ add) as (e&eq&free&_). injection eq as ->.
    cbn [scan] in scanNext. rewrite wd in scanNext.
    destruct (read_plain e) as [v|] eqn:rv;[|discriminate].
    pose proof (proj1 (all_names (rebuild_exact base) _ ) free) as unused.
    destruct (@fresh_install e v E rv unused) as [A installed].
    apply (ih (e::env) A);[|exact run|exact read].
    unfold rebuild in *. destruct (scan env) as [tr|] eqn:prior;[|discriminate].
    injection scanNext as <-. cbn [scan]. rewrite wd,rv,prior. cbn [join replay].
    rewrite base. exact installed.
Qed.

Theorem reads_iff f env rs out E :
  rebuild env=Some E -> check_declarations f env rs=Accept out ->
  ((exists ts,scan out=Some ts) <-> exists F,rebuild out=Some F /\ corresponds out F).
Proof.
  intros base run. split.
  - intros [ts p]. exact (structural base run p).
  - intros (F&built&_). unfold rebuild in built.
    destruct (scan out) as [ts|];[now exists ts|discriminate].
Qed.

Print Assumptions previous.
Print Assumptions prefix.
Print Assumptions fresh_install.
Print Assumptions structural.
Print Assumptions reads_iff.
