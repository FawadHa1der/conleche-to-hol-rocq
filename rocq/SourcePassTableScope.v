(** The actual pure source checker supplies the table scope invariant.
    Accepted former installation derives its static syntax conditions;
    every canonical or selected class entry inherits the proved bound. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockParts BlockInstall BlockPositivity BlockRecursor BlockRecCheck BlockTail CoreKnot
  FlatPosMono SourceFrame SourceScopes SourceShiftCalls SourceKnotShift CachedBlockStatic ClassCtorFacts NestedPassTableScope.
Import ListNotations.
Unset Implicit Arguments.
Module SourcePassTableScope.
Import BlockInstallation BlockPositivity BlockRecursors GeneratedRecursorCheck UniformBlockInstall FlatPositivityMono.
Theorem first:forall ops env raw rec q,checkBlockPass ops env raw rec=ret q->
  CachedBlockStatic.Holds env->CachedBlockStatic.Holds(passEnv q).
Proof.
  intros ops env raw rec q run static;unfold checkBlockPass in run.
  apply bind_ok in run as[[env1[cvs p]][formers run]];
    apply bind_ok in run as[[css sorts][constructors run]];
    apply bind_ok in run as[[ctx holes][context run]];
    apply bind_ok in run as[[rd ms][classes run]];
    apply bind_ok in run as[[ks[nfs mid]][positivity run]];
    apply bind_ok in run as[final[seeds run]];inversion run;subst q.
  exact(CachedBlockStatic.formers _ _ _ _ _ _ _ static formers).
Qed.
Theorem pass:forall mode fuel env raw rec q,CachedBlockStatic.Holds env->
  checkBlockPass(CoreKnot.opsAt mode fuel)env raw rec=ret q->
  Forall(fun entry=>Scoped(InductiveBlocks.bs_nP(passShape q))(nfType entry))(passTable q).
Proof.
  intros mode fuel env raw rec q static run.
  pose proof(first _ _ _ _ _ run static)as next.
  apply(NestedPassTableScope.pass _ _ _ _ _ run(CachedBlockStatic.scopes _ static)).
  intros d e nf normalized framed.
  exact(SourceShiftCalls.normal_frames(passEnv q)(CoreKnot.pureKnot mode fuel)
    (SourceKnotShift.framed(passEnv q)(CachedBlockStatic.scopes _ next)(CachedBlockStatic.rhs _ next)
      (CachedBlockStatic.projections _ next)fuel mode)d e nf framed normalized).
Qed.
Theorem class_entry:forall mode fuel env raw rec q,CachedBlockStatic.Holds env->
  checkBlockPass(CoreKnot.opsAt mode fuel)env raw rec=ret q->forall tys ms,
  classesNfs(CoreKnot.opsAt mode fuel)(passEnv q)(passShape q)tys(passTable q)(passClasses q)=ret ms->
  forall c entry,In entry(majorNfs(nth c ms defaultMajor))->
  Scoped(InductiveBlocks.bs_nP(passShape q))(nfType entry).
Proof.
  intros mode fuel env raw rec q static run tys ms classes c entry inside.
  assert(bound:c<length ms).
  { destruct(Nat.lt_ge_cases c(length ms));[assumption|rewrite nth_overflow in inside by assumption;contradiction]. }
  apply(proj1(Forall_forall _ _)(pass mode fuel env raw rec q static run)entry).
  exact(ClassCtorFacts.classesNfs_subset _ _ _ _ _ _ _ classes _ ltac:(apply nth_In;exact bound)entry inside).
Qed.
Theorem class_range:forall mode fuel env raw rec q,CachedBlockStatic.Holds env->
  checkBlockPass(CoreKnot.opsAt mode fuel)env raw rec=ret q->forall tys ms,
  classesNfs(CoreKnot.opsAt mode fuel)(passEnv q)(passShape q)tys(passTable q)(passClasses q)=ret ms->
  forall c entry,In entry(majorNfs(nth c ms defaultMajor))->
  fvarRange(nfType entry)<=InductiveBlocks.bs_nP(passShape q)+InductiveBlocks.blockK(passShape q).
Proof.
  intros mode fuel env raw rec q static run tys ms classes c entry inside.
  destruct(class_entry _ _ _ _ _ _ static run tys ms classes c entry inside);lia.
Qed.
Theorem class_entry_at:forall mode fuel env raw rec q,CachedBlockStatic.Holds env->
  checkBlockPass(CoreKnot.opsAt mode fuel)env raw rec=ret q->forall envC tys ms,
  classesNfs(CoreKnot.opsAt mode fuel)envC(passShape q)tys(passTable q)(passClasses q)=ret ms->
  forall c entry,In entry(majorNfs(nth c ms defaultMajor))->
  Scoped(InductiveBlocks.bs_nP(passShape q))(nfType entry).
Proof.
  intros mode fuel env raw rec q static run envC tys ms classes c entry inside.
  assert(bound:c<length ms).
  { destruct(Nat.lt_ge_cases c(length ms));[assumption|rewrite nth_overflow in inside by assumption;contradiction]. }
  apply(proj1(Forall_forall _ _)(pass mode fuel env raw rec q static run)entry).
  exact(ClassCtorFacts.classesNfs_subset _ _ _ _ _ _ _ classes _ ltac:(apply nth_In;exact bound)entry inside).
Qed.
Theorem class_range_at:forall mode fuel env raw rec q,CachedBlockStatic.Holds env->
  checkBlockPass(CoreKnot.opsAt mode fuel)env raw rec=ret q->forall envC tys ms,
  classesNfs(CoreKnot.opsAt mode fuel)envC(passShape q)tys(passTable q)(passClasses q)=ret ms->
  forall c entry,In entry(majorNfs(nth c ms defaultMajor))->
  fvarRange(nfType entry)<=InductiveBlocks.bs_nP(passShape q)+InductiveBlocks.blockK(passShape q).
Proof.
  intros mode fuel env raw rec q static run envC tys ms classes c entry inside.
  destruct(class_entry_at _ _ _ _ _ _ static run envC tys ms classes c entry inside);lia.
Qed.
End SourcePassTableScope.
Print Assumptions SourcePassTableScope.class_entry.
