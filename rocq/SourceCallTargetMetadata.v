(** Actual checked classes identify a recursive leaf's mutual member or
    outside family. Normal forms may be attached in the later constructor
    environment; the original class/member order is retained exactly. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockParts BlockInstall BlockPositivity BlockRecursor BlockRecCheck
  ClassMemberTargets ClassOwnMetadata ConstructorBatchFacts NonrecursiveCrest.
Import ListNotations.
Unset Implicit Arguments.
Module SourceCallTargetMetadata.
Import BlockInstallation BlockPositivity BlockRecursors GeneratedRecursorCheck.
Section Checked.
Variables(ops:CheckerOps)(env0 envC:Env)(p:InductiveBlocks.BlockShape)(params:list Expr)
  (ctors:list(list(ConstantVal*nat)))(rd:ClassRead)(initial:list TargetMajor)(tys:list Expr)
  (table:list NestCtorNf)(ms:list TargetMajor).
Hypothesis classes:checkBlockClasses ops env0 p params ctors=ret(rd,initial).
Hypothesis normals:classesNfs ops envC p tys table initial=ret ms.
Theorem name_map:ClassMemberTargets.NameMap p ms.
Proof. exact(ClassMemberTargets.classesNfs_names _ _ _ _ _ _ _
  (ClassMemberTargets.checked_names _ _ _ _ _ _ _ classes)normals). Qed.
Theorem member:forall ctx major m,
  ctxNames ctx=InductiveBlocks.memberNames p->NoDup(ctxNames ctx)->
  ctxNumParams ctx=InductiveBlocks.bs_nP p->length params=ctxNumParams ctx->
  In major ms->m<length(ctxNames ctx)->majorInd major=nth m(ctxNames ctx)NAnon->
  majorMember major=Some m /\majorNumParams major=ctxNumParams ctx /\
  majorArgs major=params /\length(majorArgs major)=ctxNumParams ctx.
Proof.
  intros ctx major m names unique np count inside bound named.
  apply In_nth_error in inside as[c selected].
  assert(own:majorMember major=Some m).
  { rewrite <-(name_map c major selected),named,<-names.
    exact(ConstructorBatchFacts.findNameIdx_nth _ unique _ bound). }
  pose proof(ClassOwnMetadata.classesNfs_own _ _ _ _ _ _ _ _ _
    (ClassOwnMetadata.checked_own _ _ _ _ _ _ _ classes)normals)as facts.
  pose proof(proj1(Forall_forall _ _)facts major(nth_error_In _ _ selected)m own)as data.
  destruct data as[_[_[arguments[parameterCount rest]]]].
  assert(args:majorArgs major=params).
  { rewrite arguments,<-np,<-count;apply firstn_all. }
  split;[exact own|split;[rewrite np;exact parameterCount|split;[exact args|rewrite args;exact count]]].
Qed.
Theorem outside:forall ctx major,
  ctxNames ctx=InductiveBlocks.memberNames p->In major ms->
  Name_mem(majorInd major)(ctxNames ctx)=false->majorMember major=None.
Proof.
  intros ctx major names inside absent;apply In_nth_error in inside as[c selected].
  rewrite <-(name_map c major selected),<-names.
  exact(NonrecursiveCrest.find_absent _ _ absent).
Qed.
End Checked.
End SourceCallTargetMetadata.
Print Assumptions SourceCallTargetMetadata.member.
Print Assumptions SourceCallTargetMetadata.outside.
