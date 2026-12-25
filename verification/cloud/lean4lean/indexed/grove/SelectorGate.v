(** An ordinary batch can be validated relative to the previous environment.
    No second type-check of the older history appears on the right. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax SemanticModel DeclarativeTyping
  PatternConfluence EnvDeclTheory Declarations.
From Joint Require Import PrefixMatchReplay PrefixMatchRead PrefixMatchBridge
  MotiveDeclHistory Spectrum CollapseTest.
From Grove Require Import SelectorMore SelectorPublic.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Unset Lia Cache.

Lemma reassemble E tr F extra : VEnvDeclsWF tr E ->
  extends E extra F -> VEnvDeclsWF (extra++tr) F.
Proof.
  intros old steps. induction steps;[exact old|].
  cbn [app]. eapply VEnvDeclsWF_decl;eassumption.
Qed.

Lemma split_scan env tr ds : scan env=Some tr -> Forall (fun d=>width d=plain) ds ->
  scan (ds++env)=option_map (fun extra=>extra++tr) (scan ds).
Proof.
  intros parsed ws. induction ws as [|d ds wd ws ih];[exact parsed|].
  change (width d=plain) in wd.
  change (scan (d::(ds++env))=option_map (fun extra=>extra++tr) (scan (d::ds))).
  cbn [scan]. rewrite wd,ih. destruct (read_plain d),(scan ds);reflexivity.
Qed.

Lemma select_new env ds : firstn (length ds) (ds++env:environment)=ds.
Proof.
  rewrite firstn_app, Nat.sub_diag, firstn_all, app_nil_r. reflexivity.
Qed.

Section Accepted.
Context {f:nat} {env:environment} {tr:list VDecl} {E:VEnv}
  {rs:list input_decl} {out:environment}
  (old:certified env tr E) (run:check_declarations f env rs=Accept out).
Let fresh := firstn (length rs) out.

Theorem exact ts F :
  certified out ts F <->
  exists extra,scan fresh=Some extra /\ ts=extra++tr /\ extends E extra F.
Proof.
  unfold fresh. destruct (rows run) as (ds&eq&n&ws).
  split.
  - intro st. destruct (public old run (parsed st) (history st))
      as (_&_&_&extra&ts'&len&steps).
    exists extra. split;[|auto]. rewrite eq,<-n,select_new.
    pose proof (parsed st) as scanOut. rewrite eq,(split_scan (parsed old) ws),ts' in scanOut.
    destruct (scan ds) as [head|];[|discriminate].
    injection scanOut as appEq. apply app_inv_tail in appEq. now subst head.
  - intros (extra&scanNew&->&steps).
    rewrite eq,<-n,select_new in scanNew.
    assert (parsedOut:scan out=Some (extra++tr)).
    { rewrite eq,(split_scan (parsed old) ws),scanNew. reflexivity. }
    exact (proj1 (public old run parsedOut (reassemble (history old) steps))).
Qed.

Theorem batch :
  (certifiable out <-> realizable out) /\
  (realizable out <-> exists extra F,scan fresh=Some extra /\ extends E extra F).
Proof.
  assert (cert:realizable out -> certifiable out).
  { intros (ts&F&p&h). exists ts,F. exact (proj1 (public old run p h)). }
  split;[split;[apply realize|exact cert]|]. split.
  - intro yes. destruct (cert yes) as (ts&F&st).
    destruct (proj1 (exact ts F) st) as (extra&read&_&steps).
    now exists extra,F.
  - intros (extra&F&read&steps). apply realize. exists (extra++tr),F.
    apply exact. now exists extra.
Qed.

Theorem reachable U u : vlevel_wf U u ->
  ((exists ts F, scan out=Some ts /\ VEnvDeclsWF ts F /\ equal_selectors F U u)
    <-> realizable out /\ ceiling u=Some 0).
Proof.
  intros w. split.
  - intros (ts&F&p&h&sel). destruct (public old run p h) as (_&_&spec&_).
    split;[now exists ts,F|exact (proj1 (spec U u w) sel)].
  - intros [(ts&F&p&h) cut]. destruct (public old run p h) as (_&_&spec&_).
    exists ts,F. exact (conj p (conj h (proj2 (spec U u w) cut))).
Qed.
End Accepted.

Print Assumptions reassemble.
Print Assumptions split_scan.
Print Assumptions select_new.
Print Assumptions exact.
Print Assumptions batch.
Print Assumptions reachable.
