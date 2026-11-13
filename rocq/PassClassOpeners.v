(** Actual pass and class-normalization runs derive the opener bound
    required for relocation into generated recursive rules. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import Syntax BlockParts BlockInstall BlockPositivity BlockRecursor BlockRecCheck BlockTail
  BlockHoleFacts ClassOpenerCount.
Import ListNotations.
Unset Implicit Arguments.
Module PassClassOpeners.
Import BlockInstallation BlockPositivity BlockRecursors GeneratedRecursorCheck UniformBlockInstall.
Theorem checked:forall ops env raw rec q,checkBlockPass ops env raw rec=ret q->forall tys ms,
  classesNfs ops(passEnv q)(passShape q)tys(passTable q)(passClasses q)=ret ms->forall t,
  length(majorOpeners(nth t ms defaultMajor))<=InductiveBlocks.bs_nP(passShape q)+InductiveBlocks.blockK(passShape q).
Proof.
  intros ops env raw rec q run tys ms classes t;unfold checkBlockPass in run.
  apply bind_ok in run as[[env1[cvs p]][formers run]];
    apply bind_ok in run as[[css sorts][constructors run]];
    apply bind_ok in run as[[ctx holes][context run]];
    apply bind_ok in run as[[rd majors][checked run]];
    apply bind_ok in run as[[ks[nfs mid]][positivity run]];
    apply bind_ok in run as[final[seeds run]];inversion run;subst q.
  cbn[passEnv passShape passTable passClasses]in classes|-*.
  destruct(BlockHoleFacts.blockNestCtx_shapes _ _ _ _ _ context)as[names[levels[params[count rest]]]].
  exact(ClassOpenerCount.checked _ _ _ _ _ _ _ _ _ _ checked classes ltac:(rewrite count;exact params)t).
Qed.
Theorem checked_at:forall ops env raw rec q,checkBlockPass ops env raw rec=ret q->forall envC tys ms,
  classesNfs ops envC(passShape q)tys(passTable q)(passClasses q)=ret ms->forall t,
  length(majorOpeners(nth t ms defaultMajor))<=InductiveBlocks.bs_nP(passShape q)+InductiveBlocks.blockK(passShape q).
Proof.
  intros ops env raw rec q run envC tys ms classes t;unfold checkBlockPass in run.
  apply bind_ok in run as[[env1[cvs p]][formers run]];
    apply bind_ok in run as[[css sorts][constructors run]];
    apply bind_ok in run as[[ctx holes][context run]];
    apply bind_ok in run as[[rd majors][checked run]];
    apply bind_ok in run as[[ks[nfs mid]][positivity run]];
    apply bind_ok in run as[final[seeds run]];inversion run;subst q.
  cbn[passEnv passShape passTable passClasses]in classes|-*.
  destruct(BlockHoleFacts.blockNestCtx_shapes _ _ _ _ _ context)as[names[levels[params[count rest]]]].
  pose proof(ClassOpenerCount.normals majors ops envC p tys(stateCtorNfs final)ms(ctxParams ctx)classes
    (ClassOpenerCount.classes ops env1 p(ctxParams ctx)css rd majors checked))as openers.
  pose proof(ClassOpenerCount.nth_bound ms(ctxParams ctx)openers t)as bound.
  rewrite count,params in bound;exact(Nat.le_trans _ _ _ bound(Nat.le_add_r _ _)).
Qed.
End PassClassOpeners.
Print Assumptions PassClassOpeners.checked.
