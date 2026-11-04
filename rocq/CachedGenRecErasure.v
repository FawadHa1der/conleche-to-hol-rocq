(** The complete stateful generated-recursion driver specializes to the
    pure source stage, preserving both errors and successful records. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax BlockParts BlockInstall BlockPositivity BlockRecursor BlockRecCheck SourceIndex
  CachedState CachedBlockOps CachedBlockRecCheck CachedBlockErasure CachedRecursorClassErasure
  CachedRecursorGenerationErasure CachedRecursorRulesErasure.
Import ListNotations.
Unset Implicit Arguments.
Module CachedGenRecErasure.
Import BlockInstallation BlockPositivity BlockRecursors GeneratedRecursorCheck CachedState CachedBlockErasure.
Module K:=CachedBlockRecCheck.
Ltac step:=apply binds;[|intro].
Definition shadow o:=K.mkShadowOps(fun _=>ops o)(fun _=>CachedRecursorRulesErasure.ruleOps o)flushC K.classFeROvl.
Lemma flushed:forall A(x:CheckCM A)y,Erases x y->
  Erases(bindC flushC(fun _=>bindC x(fun a=>bindC flushC(fun _=>retC a))))y.
Proof.
  intros A x y h s;specialize(h(flushed s));unfold erase,bindC,flushC in *.
  cbn[bind ret fst snd]in *;destruct(x(CachedState.flushed s))as[e|[v post]];exact h.
Qed.
Theorem generated:forall o env p nested params tbl rd ms cvs block,
  Erases(K.genRecCheck(shadow o)(SourceIndex.make env)p nested params tbl rd ms cvs block)
    (genRecCheck o env p nested params tbl rd ms cvs block).
Proof.
  intros;unfold K.genRecCheck,genRecCheck;cbn[shadow K.opsAt K.opsRuleR K.flush K.ruleEnv].
  step;[apply lifts|];step;[apply CachedRecursorGenerationErasure.stream|];step;[apply guard|];step;[apply guard|].
  step;[apply CachedRecursorClassErasure.class_normals|];step;[apply CachedRecursorGenerationErasure.all_ctors|];step;[apply guard|].
  step;[apply CachedRecursorClassErasure.maps;intro;apply CachedRecursorGenerationErasure.former|].
  step;[apply unwrap|];step;[apply CachedRecursorGenerationErasure.rec_types|].
  apply flushed;apply CachedRecursorRulesErasure.recursors.
  - apply SourceIndex.make_find.
  - apply K.overlay_lookup.
  - intros;apply CachedRecursorRulesErasure.inference;rewrite K.overlay_environment,environment;reflexivity.
Qed.
End CachedGenRecErasure.
Print Assumptions CachedGenRecErasure.generated.
