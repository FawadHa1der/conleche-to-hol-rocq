(** Pure-result correspondence for recursor classes and their indexed
    container lookup, including failed class matches and parameter checks. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From ConLeche Require Import Syntax LevelCompare BlockParts BlockInstall BlockPositivity BlockRecursor BlockRecCheck
  SourceIndex CachedState CachedBlockOps CachedBlockInstall CachedBlockRecCheck CachedBlockErasure
  CachedBlockFormerErasure BlockLookupCongruence.
Import ListNotations.
Unset Implicit Arguments.
Module CachedRecursorClassErasure.
Import BlockInstallation BlockPositivity BlockRecursors GeneratedRecursorCheck CachedState CachedBlockErasure.
Module B:=InductiveBlocks.
Module K:=CachedBlockRecCheck.
Ltac step:=apply binds;[|intro].
Theorem maps:forall A D(f:A->CheckCM D)(g:A->Result D), (forall a,Erases(f a)(g a))->forall xs,
  Erases(K.resultMapM f xs)(resultMapM g xs).
Proof. intros A D f g hf xs;induction xs;cbn[K.resultMapM resultMapM];[apply returns|];step;[apply hf|];step;[exact IHxs|apply returns]. Qed.
Theorem params:forall o env d absM pfvs xs ys,
  Erases(K.targetParamsDefEq(ops o)(SourceIndex.make env)d absM pfvs xs ys)(targetParamsDefEq o env d absM pfvs xs ys).
Proof.
  intros o env d absM pfvs xs;induction xs as[|x xs ih];intros[|y ys];cbn[K.targetParamsDefEq targetParamsDefEq];try apply returns.
  destruct(andb _ _);[|apply returns];destruct(exprEq _ _);[apply ih|].
  step;[apply infer|];step;[apply infer|];apply binds;[apply defeq|intros[];[apply ih|apply returns]].
Qed.
Theorem class_match:forall o env p tys pfvs us ds vs es,
  Erases(K.targetClassMatch(ops o)(SourceIndex.make env)p tys pfvs us ds vs es)(targetClassMatch o env p tys pfvs us ds vs es).
Proof. intros;unfold K.targetClassMatch,targetClassMatch;destruct(UniverseCompare.isEquivList us vs)as[[]|];try apply returns;apply params. Qed.
Theorem normals:forall o env p tys pfvs us ds ctors es,
  Erases(K.targetMajorNfs(ops o)(SourceIndex.make env)p tys pfvs us ds ctors es)(targetMajorNfs o env p tys pfvs us ds ctors es).
Proof.
  intros o env p tys pfvs us ds ctors es;induction es;cbn[K.targetMajorNfs targetMajorNfs];[apply returns|].
  step;[exact IHes|];destruct(existsb _ _);[step;[apply class_match|apply returns]|apply returns].
Qed.
Theorem constructors:forall env i,K.targetCtorsOf(SourceIndex.make env)i=targetCtorsOf env i.
Proof. intros;unfold K.targetCtorsOf,targetCtorsOf;apply BlockLookupCongruence.container;intro n;apply SourceIndex.make_find. Qed.
Theorem outside:forall env i us ds,Erases(K.targetOutsideInst(SourceIndex.make env)i us ds)(targetOutsideInst env i us ds).
Proof.
  intros;unfold K.targetOutsideInst,targetOutsideInst;rewrite SourceIndex.make_find.
  destruct(Env_find env i)as[ci|];[destruct ci|];try apply fail.
  step;[apply unwrap|];destruct(B.piBinders a)as[bs body];destruct body;try apply fail;apply returns.
Qed.
Theorem major:forall env p ctors pfvs fvs mty,
  Erases(K.targetMajorOf(SourceIndex.make env)p ctors pfvs fvs mty)(targetMajorOf env p ctors pfvs fvs mty).
Proof.
  intros;unfold K.targetMajorOf,targetMajorOf;destruct(getAppFn mty);try apply fail.
  destruct(B.findNameIdx _ _).
  - step;[apply unwrap|];step;[apply unwrap|];step;[apply guard|apply returns].
  - rewrite constructors;step;[apply guard|];step;[apply unwrap|];step;[apply guard|];step;[apply guard|].
    step;[apply outside|];step;[apply unwrap|];step;[apply guard|apply returns].
Qed.
Theorem pin_types:forall o env d xs,
  Erases(K.targetPinTys(ops o)(SourceIndex.make env)d xs)(targetPinTys o env d xs).
Proof. intros o env d xs;induction xs;cbn[K.targetPinTys targetPinTys];[apply returns|];step;[apply infer|exact IHxs]. Qed.
Theorem pins:forall o env rp m,
  Erases(K.targetMajorPins(ops o)(SourceIndex.make env)rp m)(targetMajorPins o env rp m).
Proof.
  intros;unfold K.targetMajorPins,targetMajorPins;destruct(majorMember m);[apply returns|].
  step;[apply pin_types|];step;[apply infer|apply returns].
Qed.
Theorem majors:forall o env p ctors pfvs keys,
  Erases(K.classMajors(ops o)(SourceIndex.make env)p ctors pfvs keys)(classMajors o env p ctors pfvs keys).
Proof.
  intros o env p ctors pfvs keys;induction keys;cbn[K.classMajors classMajors];[apply returns|].
  step;[apply major|];step;[apply pins|];step;[exact IHkeys|apply returns].
Qed.
Theorem class_normals:forall o env p tys tbl ms,
  Erases(K.classesNfs(ops o)(SourceIndex.make env)p tys tbl ms)(classesNfs o env p tys tbl ms).
Proof.
  intros o env p tys tbl ms;induction ms;cbn[K.classesNfs classesNfs];[apply returns|].
  step;[apply normals|];step;[exact IHms|apply returns].
Qed.
Theorem classes:forall o env p ps ctors,
  Erases(K.checkBlockClasses(ops o)(SourceIndex.make env)p ps ctors)(checkBlockClasses o env p ps ctors).
Proof.
  intros;unfold K.checkBlockClasses,checkBlockClasses.
  assert(hr:classRead(B.bs_nP p)(K.classNPcOf p(SourceIndex.make env))(B.bs_recs p)=
    classRead(B.bs_nP p)(classNPcOf p env)(B.bs_recs p)).
  { apply BlockLookupCongruence.reader;intro n;unfold K.classNPcOf,classNPcOf;rewrite SourceIndex.make_find;reflexivity. }
  rewrite hr;step;[apply unwrap|];step;[apply maps;intro;apply lifts|];step;[apply majors|];step;[apply guard|apply returns].
Qed.
End CachedRecursorClassErasure.
Print Assumptions CachedRecursorClassErasure.major.
Print Assumptions CachedRecursorClassErasure.classes.
