(** Error-preserving pure specialization of generated recursor checking:
    class fields, generated signatures and stream-signature comparison. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From ConLeche Require Import Syntax LevelCompare BlockParts BlockInstall BlockPositivity BlockRecursor BlockRecCheck
  SourceIndex CachedState CachedGuards CachedBlockOps CachedBlockInstall CachedBlockRecCheck CachedBlockErasure
  CachedBlockFormerErasure CachedRecursorClassErasure.
Import ListNotations.
Unset Implicit Arguments.
Module CachedRecursorGenerationErasure.
Import BlockInstallation BlockPositivity BlockRecursors GeneratedRecursorCheck CachedState CachedBlockErasure.
Module B:=InductiveBlocks.
Module K:=CachedBlockRecCheck.
Ltac step:=apply binds;[|intro].
Theorem k53:forall o env p tys mc tele dom f,
  Erases(K.targetK53(ops o)(SourceIndex.make env)p tys mc tele dom f)(targetK53 o env p tys mc tele dom f).
Proof.
  intros;unfold K.targetK53,targetK53;destruct(B.stripPis(length tele)f)as[[ds leaf]|];[|apply returns].
  destruct(negb _);[apply returns|];destruct(getAppFn leaf);try apply returns;destruct(getAppFn dom);try apply returns.
  destruct(andb _ _);[apply CachedRecursorClassErasure.class_match|apply returns].
Qed.
Theorem nodes:forall o env p tys mc tele leaf fvs i es,
  Erases(K.classNodesAgree(ops o)(SourceIndex.make env)p tys mc tele leaf fvs i es)(classNodesAgree o env p tys mc tele leaf fvs i es).
Proof.
  intros o env p tys mc tele leaf fvs i es;induction es;cbn[K.classNodesAgree classNodesAgree];[apply returns|].
  step;[apply unwrap|];step;[apply k53|];step;[apply guard|exact IHes].
Qed.
Theorem fields:forall o env p tys ms fvs es i ks,
  Erases(K.classFieldsAgree(ops o)(SourceIndex.make env)p tys ms fvs es i ks)(classFieldsAgree o env p tys ms fvs es i ks).
Proof.
  intros o env p tys ms fvs es i ks;revert i;induction ks as[|k ks ih];intro i;cbn[K.classFieldsAgree classFieldsAgree];[apply returns|].
  destruct k;[apply ih|];step;[apply unwrap|];step;[apply guard|];step;[apply nodes|apply ih].
Qed.
Theorem ctor:forall o env p tys rd ms c ca,
  Erases(K.classCtorOf(ops o)(SourceIndex.make env)p tys rd ms c ca)(classCtorOf o env p tys rd ms c ca).
Proof.
  intros;unfold K.classCtorOf,classCtorOf;step;[apply unwrap|];step;[apply lifts|];step;[apply unwrap|].
  step;[apply lifts|];step;[apply fields|];step;[apply unwrap|apply returns].
Qed.
Theorem ctors:forall o env p tys rd ms c cs,
  Erases(K.classCtorsOf(ops o)(SourceIndex.make env)p tys rd ms c cs)(classCtorsOf o env p tys rd ms c cs).
Proof. intros;apply CachedRecursorClassErasure.maps;intro;apply ctor. Qed.
Theorem all_ctors:forall o env p tys rd ms c targets,
  Erases(K.classesCtors(ops o)(SourceIndex.make env)p tys rd ms c targets)(classesCtors o env p tys rd ms c targets).
Proof.
  intros o env p tys rd ms c targets;revert c;induction targets;intro c;cbn[K.classesCtors classesCtors];[apply returns|].
  step;[apply ctors|];step;[apply IHtargets|apply returns].
Qed.
Theorem former:forall env cvs m,Erases(K.classFormerTy(SourceIndex.make env)cvs m)(classFormerTy env cvs m).
Proof.
  intros;unfold K.classFormerTy,classFormerTy;destruct(majorMember m);[apply returns|].
  rewrite SourceIndex.make_find;destruct(Env_find env(majorInd m))as[ci|];[destruct ci|];try apply fail;apply returns.
Qed.
Theorem constant:forall o env cv,Erases(K.classConstOk(ops o)(SourceIndex.make env)cv)(classConstOk o env cv).
Proof.
  intros;unfold K.classConstOk,classConstOk;rewrite SourceIndex.make_find,
    (CachedGuards.resolution_corresponds _ env(SourceIndex.make_find env)).
  repeat(step;[apply guard|]);step;[apply infer|];step;[apply sort|apply returns].
Qed.
Theorem rec_type:forall o env g k rc cvi c,
  Erases(K.classRecTyOk(ops o)(SourceIndex.make env)g k rc cvi c)(classRecTyOk o env g k rc cvi c).
Proof.
  intros;unfold K.classRecTyOk,classRecTyOk;step;[apply guard|];step;[apply guard|];step;[apply unwrap|].
  step;[apply constant|];step;[apply defeq|];step;[apply guard|apply returns].
Qed.
Theorem rec_types:forall o env g k rcs cvs cs,
  Erases(K.classRecTysOk(ops o)(SourceIndex.make env)g k rcs cvs cs)(classRecTysOk o env g k rcs cvs cs).
Proof.
  intros o env g k rcs;induction rcs;intros[|cv cvs][|c cs];cbn[K.classRecTysOk classRecTysOk];try apply returns;try apply fail.
  step;[apply rec_type|];step;[apply IHrcs|apply returns].
Qed.
Theorem stream:forall o env rcs,Erases(K.classStreamRecs(ops o)(SourceIndex.make env)rcs)(classStreamRecs o env rcs).
Proof.
  intros o env rcs;induction rcs;cbn[K.classStreamRecs classStreamRecs];[apply returns|].
  step;[apply CachedBlockFormerErasure.constant|];step;[exact IHrcs|apply returns].
Qed.
End CachedRecursorGenerationErasure.
Print Assumptions CachedRecursorGenerationErasure.all_ctors.
Print Assumptions CachedRecursorGenerationErasure.rec_types.
