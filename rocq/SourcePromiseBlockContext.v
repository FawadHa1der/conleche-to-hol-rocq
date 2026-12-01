(** The positivity context stores only finite block data. Its source
    lookup field is supplied by interpretation, never captured in the
    executable deferred program. Pure context operations ignore that field. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax BlockPositivity BlockRecCheck SourceDiagnosticBlockData.
Import ListNotations.
Unset Implicit Arguments.
Module SourcePromiseBlockContext.
Module P:=BlockPositivity.
Record Context:=mkContext{
 ctxNames:list Name;ctxLps:list Name;ctxNumParams:nat;ctxNumIndices:list nat;
 ctxParams:list Expr;ctxSort:Level}.
Definition realize ctx find:=P.mkNestCtx(ctxNames ctx)(ctxLps ctx)(ctxNumParams ctx)
 (ctxNumIndices ctx)(ctxParams ctx)(ctxSort ctx)find.
Definition plain ctx:=realize ctx(fun _=>None).
Definition hiAt ctx:=P.hiAt(plain ctx).
Definition rootHoles ctx:=P.rootHoles(plain ctx).
Definition nestHoleAt ctx:=P.nestHoleAt(plain ctx).
Definition nestHoleImg ctx:=P.nestHoleImg(plain ctx).
Definition nestCtorNf ctx:=P.nestCtorNf(plain ctx).
Definition rootParams ctx:=P.rootParams(plain ctx).
Definition nestWalkStack ctx:=P.nestWalkStack(plain ctx).
Definition nestUniform ctx:=SourceDiagnosticBlockData.nestUniform(plain ctx).
Definition nestSeedOf ctx:=P.nestSeedOf(plain ctx).
Definition classSeeds ctx:=GeneratedRecursorCheck.classSeeds(plain ctx).
Lemma hi_exact ctx find:P.hiAt(realize ctx find)=hiAt ctx.
Proof. reflexivity. Qed.
Lemma roots_exact ctx find:P.rootHoles(realize ctx find)=rootHoles ctx.
Proof. reflexivity. Qed.
Lemma hole_exact ctx find:P.nestHoleAt(realize ctx find)=nestHoleAt ctx.
Proof. reflexivity. Qed.
Lemma image_exact ctx find prog:P.nestHoleImg(realize ctx find)prog=nestHoleImg ctx prog.
Proof.
 unfold nestHoleImg;induction prog;[reflexivity|cbn[P.nestHoleImg];rewrite IHprog;reflexivity].
Qed.
Lemma normal_exact ctx find prog:P.nestCtorNf(realize ctx find)prog=nestCtorNf ctx prog.
Proof. unfold P.nestCtorNf,nestCtorNf;rewrite image_exact;reflexivity. Qed.
Lemma root_params_exact ctx find:P.rootParams(realize ctx find)=rootParams ctx.
Proof. reflexivity. Qed.
Lemma stack_exact ctx find:P.nestWalkStack(realize ctx find)=nestWalkStack ctx.
Proof. reflexivity. Qed.
Lemma first_bad_exact ctx find cs:SourceDiagnosticBlockData.firstBad(realize ctx find)cs=
 SourceDiagnosticBlockData.firstBad(plain ctx)cs.
Proof. induction cs;cbn[SourceDiagnosticBlockData.firstBad];[reflexivity|rewrite IHcs;reflexivity]. Qed.
Lemma groups_bad_exact ctx find css:SourceDiagnosticBlockData.firstBadGroup(realize ctx find)css=
 SourceDiagnosticBlockData.firstBadGroup(plain ctx)css.
Proof. induction css;cbn[SourceDiagnosticBlockData.firstBadGroup];[reflexivity|rewrite first_bad_exact,IHcss;reflexivity]. Qed.
Lemma uniform_exact ctx find css:SourceDiagnosticBlockData.nestUniform(realize ctx find)css=nestUniform ctx css.
Proof. unfold nestUniform,SourceDiagnosticBlockData.nestUniform;rewrite groups_bad_exact;reflexivity. Qed.
Lemma seed_exact ctx find:P.nestSeedOf(realize ctx find)=nestSeedOf ctx.
Proof. reflexivity. Qed.
Lemma seeds_exact ctx find:GeneratedRecursorCheck.classSeeds(realize ctx find)=classSeeds ctx.
Proof. reflexivity. Qed.
End SourcePromiseBlockContext.
Print Assumptions SourcePromiseBlockContext.image_exact.
Print Assumptions SourcePromiseBlockContext.uniform_exact.
