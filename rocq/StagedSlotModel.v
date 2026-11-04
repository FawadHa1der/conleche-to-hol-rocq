(** Slot construction with the exact source environment staging: class
    recognition runs before constructor installation, while normalization
    and class constructor reading run afterwards. Only their pure metadata
    is combined; no checker call is replayed in a changed environment. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  BlockParts BlockInstall BlockPositivity BlockRecursor BlockRecCheck OpenTyping FlatPosMono
  FlatBlockAccess CtorDataExtraction FlatRecordedData RecursiveMinor ClassReadBounds ClassFieldBounds ClassCtorFacts
  ClassMemberTargets FormerCheckFacts GeneratedSlotList GeneratedSlotModel GrowingSlotModel.
Import ListNotations.
Unset Implicit Arguments.
Module StagedSlotModel.
Import BlockInstallation BlockPositivity BlockRecursors GeneratedRecursorCheck OpenTyping FlatPositivityMono.
Section Slots.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(cval:Name->(Name->nat)->V)(env classenv:Env)(phi:Name->nat)(ops:CheckerOps)(ctx:NestCtx)(ids:nat->list Expr).
Hypothesis whnf:WhnfTypeReading cval env phi ops.
Hypothesis arity:forall m name,nth_error(ctxNames ctx)m=Some name->nestArity ctx name-length(ctxParams ctx)=length(ids m).
Theorem checked:forall p tys params ctors rd majors ms c ca x table holes out d g recOf rlvls rhs,
  ctxNames ctx=InductiveBlocks.memberNames p->Name_nodup(ctxNames ctx)=true->
  checkBlockClasses ops env p params ctors=ret(rd,majors)->classesNfs ops classenv p tys table majors=ret ms->
  ConstructorDataExtraction.DatumMatches ops env ctx holes ca out d->Scoped(hiAt ctx 0)(FlatBlockAccessibility.datumCrest d)->
  (forall e,In e(ctxParams ctx)->bvarBound e=0)->classCtorOf ops classenv p tys rd ms c ca=ret x->
  NoDup(map nfCtor table)->In(FlatRecordedData.record ctx ca d)table->classGenRule g recOf rlvls c x=Some rhs->
  exists slots,Forall2(GeneratedSlotModel.Matches ctx ids d ms)(GeneratedSlotList.rows x)slots /\ Forall(RecursiveMinor.SlotOk ctx ids d)slots.
Proof.
  intros p tys params ctors rd majors ms c ca x table holes out d g recOf rlvls rhs hn hu hc hf hd hs hp hctor htable hin hg.
  destruct(ClassFieldBounds.checked_bounds _ _ _ _ _ _ _ hc)as[hlen[hb hr]].
  rewrite <-(ClassFieldBounds.classesNfs_length _ _ _ _ _ _ _ hf)in hb.
  assert(hmap:ClassMemberTargets.NameMap p ms).
  { eapply ClassMemberTargets.classesNfs_names;[eapply ClassMemberTargets.checked_names;exact hc|exact hf]. }
  pose proof(proj1(ClassFieldBounds.classCtorOf_bounds _ _ _ _ _ _ _ _ _ hb hctor))as hclass.
  apply(GrowingSlotModel.checked_slots C M H cval env phi ops ctx ids whnf arity
    classenv p tys rd ms c ca x table holes out d g recOf rlvls rhs hn(FormerCheckFacts.name_nodup_true _ hu)hmap hb hd hs hp hctor).
  - intros e he;exact(ClassCtorFacts.classesNfs_subset _ _ _ _ _ _ _ hf(nth c ms defaultMajor)(nth_In _ _ hclass)e he).
  - exact htable.
  - exact hin.
  - exact hg.
Qed.
End Slots.
End StagedSlotModel.
Print Assumptions StagedSlotModel.checked.
