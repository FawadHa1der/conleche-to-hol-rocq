(** Actual pass and class-normalization runs derive the opener bound
    required for relocation into generated recursive rules. *)
From Stdlib Require Import Lists.List.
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
End PassClassOpeners.
Print Assumptions PassClassOpeners.checked.
