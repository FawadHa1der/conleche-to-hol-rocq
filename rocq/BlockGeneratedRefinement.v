(** Success refinement for the remaining generated-recursion pipeline.
    This joins independent finite cache witnesses without changing the
    source's generated types, rule overlay or stored rule bodies. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax BlockParts BlockInstall BlockPositivity BlockRecursor BlockRecCheck
  ResultRefinement BlockStageRefinement BlockClassRefinement.
Import ListNotations.
Unset Implicit Arguments.
Module BlockGeneratedRefinement.
Import BlockInstallation BlockPositivity BlockRecursors GeneratedRecursorCheck ResultRefinement.
Section Operations.
Variables(o o':CheckerOps).
Hypothesis ops:OpsRefines o o'.
Theorem class_normals:forall ms env p tys table,
  Refines(classesNfs o env p tys table ms)(classesNfs o' env p tys table ms).
Proof.
  intro ms;induction ms;intros;cbn[classesNfs];[apply reflexive|].
  apply bind_refines;[apply BlockClassRefinement.normals;exact ops|intro];apply bind_refines;[apply IHms|intro;apply reflexive].
Qed.
Theorem k53:forall env p tys mc tele majDom f,
  Refines(targetK53 o env p tys mc tele majDom f)(targetK53 o' env p tys mc tele majDom f).
Proof.
  intros;unfold targetK53;destruct(InductiveBlocks.stripPis _ _)as[[teleW leafW]|];[|apply reflexive].
  destruct(negb _);[apply reflexive|];destruct(getAppFn leafW), (getAppFn majDom);try apply reflexive.
  destruct(andb _ _);[apply BlockClassRefinement.class_match;exact ops|apply reflexive].
Qed.
Theorem nodes:forall es env p tys mc tele leaf fvs i,
  Refines(classNodesAgree o env p tys mc tele leaf fvs i es)(classNodesAgree o' env p tys mc tele leaf fvs i es).
Proof.
  intro es;induction es;intros;cbn[classNodesAgree];[apply reflexive|].
  apply bind_refines;[apply reflexive|intro];apply bind_refines;[apply k53|intro];apply bind_refines;[apply reflexive|intro;apply IHes].
Qed.
Theorem fields:forall ks env p tys ms fvs es i,
  Refines(classFieldsAgree o env p tys ms fvs es i ks)(classFieldsAgree o' env p tys ms fvs es i ks).
Proof.
  intro ks;induction ks as[|k ks ih];intros;[apply reflexive|];destruct k;cbn[classFieldsAgree];[apply ih|].
  apply bind_refines;[apply reflexive|intro];apply bind_refines;[apply reflexive|intro];apply bind_refines;[apply nodes|intro;apply ih].
Qed.
Theorem ctor:forall env p tys rd ms c ca,
  Refines(classCtorOf o env p tys rd ms c ca)(classCtorOf o' env p tys rd ms c ca).
Proof.
  intros;unfold classCtorOf;repeat first[solve[eauto using fields with refinement]|apply bind_refines;[|intro]].
Qed.
Theorem ctors:forall env p tys rd ms c cs,
  Refines(classCtorsOf o env p tys rd ms c cs)(classCtorsOf o' env p tys rd ms c cs).
Proof. intros;apply BlockClassRefinement.maps;intro;apply ctor. Qed.
Theorem all_ctors:forall targets env p tys rd ms c,
  Refines(classesCtors o env p tys rd ms c targets)(classesCtors o' env p tys rd ms c targets).
Proof.
  intro targets;induction targets;intros;cbn[classesCtors];[apply reflexive|].
  apply bind_refines;[apply ctors|intro];apply bind_refines;[apply IHtargets|intro;apply reflexive].
Qed.
Theorem constant:forall env cv,Refines(classConstOk o env cv)(classConstOk o' env cv).
Proof. intros;unfold classConstOk;steps. Qed.
Theorem rec_type:forall env g k rc cvi c,Refines(classRecTyOk o env g k rc cvi c)(classRecTyOk o' env g k rc cvi c).
Proof. intros;unfold classRecTyOk;repeat first[solve[eauto using constant with refinement]|apply bind_refines;[|intro]]. Qed.
Theorem rec_types:forall rcs env g k cvs cs,Refines(classRecTysOk o env g k rcs cvs cs)(classRecTysOk o' env g k rcs cvs cs).
Proof.
  intro rcs;induction rcs;intros env g k[|cv cvs][|c cs];cbn[classRecTysOk];try apply reflexive.
  apply bind_refines;[apply rec_type|intro];apply bind_refines;[apply IHrcs|intro;apply reflexive].
Qed.
Theorem rule:forall envT envR cv n gen,Refines(classRuleOk o envT envR cv n gen)(classRuleOk o' envT envR cv n gen).
Proof. intros;unfold classRuleOk;steps. Qed.
Theorem rules:forall xs envT envR g recOf cv c,
  Refines(classRulesOk o envT envR g recOf cv c xs)(classRulesOk o' envT envR g recOf cv c xs).
Proof.
  intro xs;induction xs;intros;cbn[classRulesOk];[apply reflexive|].
  apply bind_refines;[apply reflexive|intro];apply bind_refines;[apply rule|intro];apply bind_refines;[apply IHxs|intro;apply reflexive].
Qed.
Theorem rec_rules:forall cvs cs envT envR g recOf,
  Refines(classRecsRulesOk o envT envR g recOf cvs cs)(classRecsRulesOk o' envT envR g recOf cvs cs).
Proof.
  intro cvs;induction cvs;intros[|c cs]envT envR g recOf;cbn[classRecsRulesOk];try apply reflexive.
  apply bind_refines;[apply rules|intro];apply bind_refines;[apply IHcvs|intro;apply reflexive].
Qed.
Theorem stream:forall rcs env,Refines(classStreamRecs o env rcs)(classStreamRecs o' env rcs).
Proof.
  intro rcs;induction rcs;intro env;cbn[classStreamRecs];[apply reflexive|].
  apply bind_refines;[apply BlockStageRefinement.constant;exact ops|intro];apply bind_refines;[apply IHrcs|intro;apply reflexive].
Qed.
Theorem generated:forall env p nested params tbl rd ms cvs block,
  Refines(genRecCheck o env p nested params tbl rd ms cvs block)(genRecCheck o' env p nested params tbl rd ms cvs block).
Proof.
  intros;unfold genRecCheck;repeat first[
    solve[eauto using stream,class_normals,all_ctors,rec_types,rec_rules with refinement]|apply bind_refines;[|intro]].
Qed.
End Operations.
End BlockGeneratedRefinement.
Print Assumptions BlockGeneratedRefinement.generated.
