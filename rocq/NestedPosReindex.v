(** Reindex recorded positivity checks without replaying a checker in a larger
    environment. [pinned] retains the environment of every operation that
    actually ran; the new environment argument is ignored deliberately.
    This is a syntactic transport, not operational environment monotonicity. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax BlockInstall BlockPositivity NestedPosDeriv
  SourceNodeRuns NestedPosRecords.
Import ListNotations.
Unset Implicit Arguments.
Module NestedPosReindex.
Import BlockInstallation BlockPositivity NestedPositivity.
Definition pinned (ops:CheckerOps) (checkedEnv:Env):CheckerOps:=
  mkCheckerOps (fun _=>opInfer ops checkedEnv) (fun _=>opDefEq ops checkedEnv)
    (fun _=>opEnsureSort ops checkedEnv) (fun _=>opWhnf ops checkedEnv).
Definition SameAt (a:CheckerOps) (ea:Env) (b:CheckerOps) (eb:Env):Prop:=
  (forall d e,opInfer a ea d e=opInfer b eb d e) /\
  (forall d e,opEnsureSort a ea d e=opEnsureSort b eb d e) /\
  (forall d e,opWhnf a ea d e=opWhnf b eb d e).
Lemma same_sym:forall a ea b eb,SameAt a ea b eb->SameAt b eb a ea.
Proof. intros a ea b eb [hi [hs hw]];repeat split;intros;symmetry;auto. Qed.
Lemma pinned_same:forall ops env env',SameAt ops env (pinned ops env) env'.
Proof. intros;repeat split;reflexivity. Qed.
Theorem derivation:forall a ea b eb ctx,SameAt a ea b eb->forall j ts,
  PosD a ea ctx j ts->PosD b eb ctx j ts.
Proof.
  intros a ea b eb ctx [hi [hs hw]] j ts derived;induction derived.
  - eapply pos_const;[rewrite <-hw;exact H|exact H0].
  - eapply pos_pi;[rewrite <-hw;exact H|exact H0|exact H1|exact IHderived].
  - eapply pos_hole;try eassumption;rewrite <-hw;exact H.
  - eapply pos_frame_hole;try eassumption;rewrite <-hw;exact H.
  - eapply pos_cont_new;try eassumption;rewrite <-hw;exact H.
  - eapply pos_cont_hit;try eassumption;rewrite <-hw;exact H.
  - eapply pos_frame;try eassumption.
    destruct H8 as [ty run];exists ty;rewrite <-hi;exact run.
  - constructor.
  - eapply pos_ctors_cons;try eassumption.
    + rewrite <-hi;exact H1.
    + rewrite <-hs;exact H2.
  - constructor.
  - eapply pos_tele_cons;eassumption.
  - eapply pos_seed;eassumption.
Qed.
Theorem derivation_iff:forall a ea b eb ctx,SameAt a ea b eb->forall j ts,
  PosD a ea ctx j ts<->PosD b eb ctx j ts.
Proof. intros;split;apply derivation;[assumption|apply same_sym;assumption]. Qed.
Theorem reindex:forall ops env env' ctx j ts,
  PosD ops env ctx j ts<->PosD(pinned ops env)env' ctx j ts.
Proof. intros;apply derivation_iff;apply pinned_same. Qed.
Theorem runs:forall ops env env' ctx t,
  SourceNodeRuns.Runs ops env ctx t<->SourceNodeRuns.Runs(pinned ops env)env' ctx t.
Proof. intros;unfold SourceNodeRuns.Runs;rewrite <-reindex;reflexivity. Qed.
Theorem forest:forall ops env env' ctx ts,
  SourceNodeRuns.Forest ops env ctx ts<->SourceNodeRuns.Forest(pinned ops env)env' ctx ts.
Proof.
  intros;unfold SourceNodeRuns.Forest;repeat rewrite Forall_forall.
  split;intros all t member;[apply (proj1(runs ops env env' ctx t))|apply(proj2(runs ops env env' ctx t))];auto.
Qed.
Theorem ctors_records:forall ops env env' ctx tbl prog hi us ds names holes cs,
  NestedPosRecords.CtorsRec ops env ctx tbl prog hi us ds names holes cs<->
  NestedPosRecords.CtorsRec(pinned ops env)env' ctx tbl prog hi us ds names holes cs.
Proof.
  intros;unfold NestedPosRecords.CtorsRec;split;intros recorded x member crest ks nds cur trees run derived;
    eapply recorded;try eassumption.
  - apply(proj2(reindex ops env env' ctx _ _));exact derived.
  - apply(proj1(reindex ops env env' ctx _ _));exact derived.
Qed.
Theorem frame_records:forall ops env env' ctx tbl prog us ds grp,
  NestedPosRecords.FrameRec ops env ctx tbl prog us ds grp<->
  NestedPosRecords.FrameRec(pinned ops env)env' ctx tbl prog us ds grp.
Proof.
  intros;unfold NestedPosRecords.FrameRec;split;intros recorded cs run;
    [apply(proj1(ctors_records ops env env' ctx _ _ _ _ _ _ _ _))|
     apply(proj2(ctors_records ops env env' ctx _ _ _ _ _ _ _ _))];auto.
Qed.
Theorem tree_records:forall ops env env' ctx tbl trees,
  NestedPosRecords.TreeRec ops env ctx tbl trees<->
  NestedPosRecords.TreeRec(pinned ops env)env' ctx tbl trees.
Proof.
  intros;split;intro recorded;induction recorded;constructor;try assumption.
  - apply(proj1(frame_records ops env env' ctx _ _ _ _ _));exact H.
  - apply(proj2(frame_records ops env env' ctx _ _ _ _ _));exact H.
Qed.
End NestedPosReindex.
Print Assumptions NestedPosReindex.reindex.
Print Assumptions NestedPosReindex.tree_records.
