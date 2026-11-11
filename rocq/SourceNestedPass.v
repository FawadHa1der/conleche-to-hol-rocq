(** Actual pure-knot block acceptance supplies the full root and seed
    derivations with exact table provenance. Whnf frame preservation is
    discharged from the source knot and inherited stored syntax scopes. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax BlockParts BlockInstall BlockTail CoreReduction CoreKnot
  SourceFrame SourceShiftCalls SourceKnotShift CachedBlockStatic FormerCheckFacts NestedPassDerivation.
Unset Implicit Arguments.
Module SourceNestedPass.
Import BlockInstallation UniformBlockInstall.
Lemma first_stage:forall ops env raw rec q,checkBlockPass ops env raw rec=ret q->
  exists cvs p,checkBlockInds ops env raw rec=ret(passEnv q,(cvs,p)).
Proof.
  intros ops env raw rec q run;unfold checkBlockPass in run.
  apply bind_ok in run as[[env1[cvs p]][formers run]].
  apply bind_ok in run as[[css sorts][ctors run]];apply bind_ok in run as[[ctx holes][context run]].
  apply bind_ok in run as[[rd ms][classes run]];apply bind_ok in run as[[kinds[normals st]][positive run]].
  apply bind_ok in run as[final[seeds run]].
  inversion run;subst q;exists cvs,p;exact formers.
Qed.
Theorem pass:forall mode fuel env raw rec q,CachedBlockStatic.Holds env->
  NoDup(InductiveBlocks.memberNames raw)->checkBlockPass(CoreKnot.opsAt mode fuel)env raw rec=ret q->
  NestedPassDerivation.Evidence(CoreKnot.opsAt mode fuel)q.
Proof.
  intros mode fuel env raw rec q static unique run.
  destruct(first_stage _ _ _ _ _ run)as[cvs[p former_run]].
  pose proof(CachedBlockStatic.formers _ _ _ _ _ _ _ static former_run)as next_static.
  apply(NestedPassDerivation.pass(CoreKnot.opsAt mode fuel)env raw rec q run
    (CachedBlockStatic.scopes env static)unique).
  intros d e w executed framed.
  exact(SourceShiftCalls.normal_frames(passEnv q)(CoreKnot.pureKnot mode fuel)
    (SourceKnotShift.framed(passEnv q)(CachedBlockStatic.scopes _ next_static)(CachedBlockStatic.rhs _ next_static)
      (CachedBlockStatic.projections _ next_static)fuel mode)d e w framed executed).
Qed.
Theorem block:forall mode fuel env decl raw out,CachedBlockStatic.Holds env->
  checkBlock(CoreKnot.opsAt mode fuel)env decl raw=ret out->exists q,
    checkBlockPass(CoreKnot.opsAt mode fuel)env raw(InductiveBlocks.blockRawRec raw)=ret q /\
    checkBlockTail(CoreKnot.opsAt mode fuel)decl q=ret out /\NestedPassDerivation.Evidence(CoreKnot.opsAt mode fuel)q.
Proof.
  intros mode fuel env decl raw out static run;destruct(checkBlock_run _ _ _ _ _ run)as[ctors[names[q[hp ht]]]].
  exists q;split;[exact hp|split;[exact ht|apply(pass mode fuel env raw(InductiveBlocks.blockRawRec raw)q static);[|exact hp]]].
  apply FormerCheckFacts.name_nodup_true;exact names.
Qed.
End SourceNestedPass.
Print Assumptions SourceNestedPass.block.
