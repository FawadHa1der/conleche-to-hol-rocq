(** All indexed constructor and index-sort guards retain the pure
    installer's success and error behavior in its pure specialization. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From ConLeche Require Import Syntax LevelCompare BlockParts BlockInstall SourceIndex CachedState CachedGuards
  CachedBlockOps CachedBlockInstall CachedBlockErasure CachedBlockFormerErasure.
Import ListNotations.
Unset Implicit Arguments.
Module CachedBlockConstructorErasure.
Import BlockInstallation CachedState CachedBlockErasure.
Module B:=InductiveBlocks.
Module K:=CachedBlockInstall.
Local Opaque UniverseCompare.isEquiv UniverseCompare.leq.
Ltac step:=apply binds;[|intro].
Theorem fields:forall o env prop large sort np fvs idx n,
  Erases(K.checkStructFieldSortsI(ops o)(SourceIndex.make env)prop large sort np fvs idx n)
    (checkStructFieldSortsI o env prop large sort np fvs idx n).
Proof.
  intros o env prop large u np fvs idx n;induction n;cbn[K.checkStructFieldSortsI checkStructFieldSortsI];[apply returns|].
  step;[apply unwrap|];step;[apply infer|];step;[apply sort|];step.
  - destruct prop,large;cbn[negb].
    + apply guard.
    + apply returns.
    + step;[apply unwrap|apply guard].
    + step;[apply unwrap|apply guard].
  - step;[exact IHn|apply returns].
Qed.
Theorem constructor:forall o env0 env t lps np ni u prop large cv nf cvTa,
  Erases(K.checkSumCtor(ops o)(SourceIndex.make env0)(SourceIndex.make env)t lps np ni u prop large cv nf cvTa)
    (checkSumCtor o env0 env t lps np ni u prop large cv nf cvTa).
Proof.
  intros;unfold K.checkSumCtor,checkSumCtor.
  step;[apply CachedBlockFormerErasure.constant|];step;[apply unwrap|];step;[apply guard|].
  step;[apply unwrap|];step;[apply unwrap|];step;[apply CachedBlockFormerErasure.domains|].
  step;[apply unwrap|];step;[apply guard|].
  assert(hf:forall xs,forallb(fun x=>CachedGuards.constsResolveFP(SourceIndex.make env0)(fvarTypeD x))xs=
    forallb(fun x=>constsResolve env0(fvarTypeD x))xs).
  { intro xs;induction xs as[|x xs ih];[reflexivity|];cbn[forallb];rewrite(CachedGuards.resolution_corresponds _ env0(SourceIndex.make_find env0)),ih;reflexivity. }
  assert(he:forall xs,forallb(CachedGuards.constsResolveFP(SourceIndex.make env0))xs=forallb(constsResolve env0)xs).
  { intro xs;induction xs as[|x xs ih];[reflexivity|];cbn[forallb];rewrite(CachedGuards.resolution_corresponds _ env0(SourceIndex.make_find env0)),ih;reflexivity. }
  rewrite hf,he;step;[apply guard|];step;[apply guard|];step;[apply fields|apply returns].
Qed.
Theorem constructors:forall o env0 env t lps np ni u prop large cvTa cs,
  Erases(K.checkSumCtors(ops o)(SourceIndex.make env0)(SourceIndex.make env)t lps np ni u prop large cvTa cs)
    (checkSumCtors o env0 env t lps np ni u prop large cvTa cs).
Proof.
  intros o env0 env t lps np ni u prop large cvTa cs;induction cs as[|[cv nf]cs ih];cbn[K.checkSumCtors checkSumCtors];[apply returns|].
  step;[apply constructor|];step;[exact ih|apply returns].
Qed.
Theorem block:forall o env0 env p ms,
  Erases(K.checkBlockCtors(ops o)(SourceIndex.make env0)(SourceIndex.make env)p ms)(checkBlockCtors o env0 env p ms).
Proof.
  intros o env0 env p ms;induction ms as[|[m cv]ms ih];cbn[K.checkBlockCtors checkBlockCtors];[apply returns|].
  step;[apply constructors|];step;[exact ih|apply returns].
Qed.
Theorem indices:forall o env p ms,
  Erases(K.checkBlockIdxSorts(ops o)(SourceIndex.make env)p ms)(checkBlockIdxSorts o env p ms).
Proof.
  intros o env p ms;induction ms as[|[m cv]ms ih];cbn[K.checkBlockIdxSorts checkBlockIdxSorts];[apply returns|].
  step;[apply unwrap|];step;[apply fields|];step;[exact ih|apply returns].
Qed.
End CachedBlockConstructorErasure.
Print Assumptions CachedBlockConstructorErasure.constructor.
Print Assumptions CachedBlockConstructorErasure.block.
Print Assumptions CachedBlockConstructorErasure.indices.
