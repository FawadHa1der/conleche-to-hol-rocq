(** Error-preserving pure specialization of the indexed cached former
    checks, including normalized telescopes and reverse domain agreement. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From ConLeche Require Import Syntax LevelCompare BlockParts BlockInstall SourceIndex CachedState CachedGuards
  CachedIndexedValues CachedBlockOps CachedBlockInstall CachedBlockErasure.
Import ListNotations.
Unset Implicit Arguments.
Module CachedBlockFormerErasure.
Import BlockInstallation CachedState CachedBlockErasure.
Module B:=InductiveBlocks.
Module K:=CachedBlockInstall.
Ltac step:=apply binds;[|intro].
Theorem constant:forall o env cv,Erases(K.checkConstantVal(ops o)(SourceIndex.make env)cv)(checkConstantVal o env cv).
Proof.
  intros;unfold K.checkConstantVal,checkConstantVal.
  rewrite SourceIndex.make_find,(CachedGuards.resolution_corresponds _ env(SourceIndex.make_find env)),
    (CachedIndexedValues.error_reference _ env(SourceIndex.make_find env)).
  repeat(step;[apply guard|]);step;[apply infer|];step;[apply sort|apply returns].
Qed.
Theorem telescope:forall o env n i e,Erases(K.whnfTelescope(ops o)(SourceIndex.make env)i n e)(whnfTelescope o env i n e).
Proof.
  intros o env n;induction n as[|n ih];intros i e;cbn[K.whnfTelescope whnfTelescope];step;[apply whnf| |apply whnf|].
  - destruct a;try apply fail;apply returns.
  - destruct a;try apply fail;step;[apply ih|apply returns].
Qed.
Theorem sum:forall o env cv n cv0,Erases(K.checkSumTele(ops o)(SourceIndex.make env)cv n cv0)(checkSumTele o env cv n cv0).
Proof.
  intros;unfold K.checkSumTele,checkSumTele.
  destruct(B.stripPis n(cv_type cv0))as[[bs body]|];[destruct body|];try apply returns.
  all:step;[apply telescope|];step;[apply constant|apply returns].
Qed.
Theorem tele:forall o env np ms,Erases(K.checkBlockTele(ops o)(SourceIndex.make env)np ms)(checkBlockTele o env np ms).
Proof.
  intros;unfold K.checkBlockTele,checkBlockTele;step;[apply constant|];step;[apply sum|];step;[apply unwrap|].
  destruct(snd a1);try apply fail;step;[apply guard|apply returns].
Qed.
Theorem teles:forall o env np ms,Erases(K.checkBlockTeles(ops o)(SourceIndex.make env)np ms)(checkBlockTeles o env np ms).
Proof.
  intros o env np ms;induction ms;cbn[K.checkBlockTeles checkBlockTeles];[apply returns|].
  step;[apply tele|];step;[exact IHms|apply returns].
Qed.
Theorem domains:forall o env kind off fvs doms n,
  Erases(K.checkDomsAt(ops o)(SourceIndex.make env)kind off fvs doms n)(checkDomsAt o env kind off fvs doms n).
Proof.
  intros o env kind off fvs doms n;induction n;cbn[K.checkDomsAt checkDomsAt];[apply returns|].
  step;[apply unwrap|];step;[apply unwrap|];step;[apply defeq|];step;[apply guard|exact IHn].
Qed.
Theorem agree:forall o env np cv0 s0 cvs,
  Erases(K.checkBlockAgree(ops o)(SourceIndex.make env)np cv0 s0 cvs)(checkBlockAgree o env np cv0 s0 cvs).
Proof.
  intros o env np cv0 s0 cvs;induction cvs as[|[cv u]cvs ih];cbn[K.checkBlockAgree checkBlockAgree];[apply returns|].
  step;[apply unwrap|];step;[apply unwrap|];step;[apply guard|];step;[apply domains|].
  step;[apply unwrap|];step;[apply guard|exact ih].
Qed.
End CachedBlockFormerErasure.
Print Assumptions CachedBlockFormerErasure.constant.
Print Assumptions CachedBlockFormerErasure.telescope.
Print Assumptions CachedBlockFormerErasure.agree.
