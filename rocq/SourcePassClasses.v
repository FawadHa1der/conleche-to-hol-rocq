(** The actual pass determines its class-reader fields. A separately
    retained block context is identified by its executed context check;
    no class-reading facts are inferred from semantic model membership. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax BlockParts BlockInstall BlockPositivity BlockRecursor BlockRecCheck BlockTail.
Unset Implicit Arguments.
Module SourcePassClasses.
Import BlockInstallation BlockPositivity BlockRecursors GeneratedRecursorCheck UniformBlockInstall.
Theorem checked:forall ops env rawp q ctx holes,
  checkBlockPass ops env rawp(InductiveBlocks.blockRawRec rawp)=ret q->
  blockNestCtx(passShape q)(passFormers q)(Env_find(passEnv q))=ret(ctx,holes)->
  passParams q=ctxParams ctx /\
  checkBlockClasses ops(passEnv q)(passShape q)(ctxParams ctx)(passCtors q)=ret(passReading q,passClasses q).
Proof.
  intros ops env rawp q ctx holes hr hc;unfold checkBlockPass in hr.
  apply bind_ok in hr as[[env1[cvs p]][hi hr]];apply bind_ok in hr as[[ctors sorts][hg hr]];
    apply bind_ok in hr as[[ctx0 holes0][hctx hr]];apply bind_ok in hr as[[rd ms][hclasses hr]];
    apply bind_ok in hr as[[kinds[nfs st]][hp hr]];apply bind_ok in hr as[st'[hs hr]].
  inversion hr;subst q;cbn[passShape passFormers passEnv]in hc.
  rewrite hctx in hc;inversion hc;subst ctx0 holes0;split;[reflexivity|exact hclasses].
Qed.
End SourcePassClasses.
Print Assumptions SourcePassClasses.checked.
