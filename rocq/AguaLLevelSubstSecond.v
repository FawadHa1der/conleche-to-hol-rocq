(** The original second recursive substitution retains the first result,
    then allocates the source max/imax constructor from both actual results. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import Syntax LevelCompare X64Words AguaL AguaLStage AguaLArenaNameGraph AguaLArenaNameLevelState AguaLArenaLevelGraph AguaLArenaLevelNodeGraph AguaLFrontNameMeaning
 AguaLTemporaryLevelCode AguaLRuntimeLevelMeaning AguaLRuntimeLevelGrowth AguaLRuntimeLevelShape AguaLRuntimeSelectedReturn
 AguaLLevelSimplifyContract AguaLLevelSubstCode AguaLLevelSubstContract AguaLLevelSubstCalls.
Import ListNotations X64Words AguaL AguaLStage AguaLArenaNameGraph AguaLArenaNameLevelState AguaLArenaLevelGraph AguaLArenaLevelNodeGraph AguaLFrontNameMeaning
 AguaLTemporaryLevelCode AguaLRuntimeLevelMeaning AguaLRuntimeLevelGrowth AguaLRuntimeLevelShape AguaLRuntimeSelectedReturn
 AguaLLevelSimplifyContract AguaLLevelSubstCode AguaLLevelSubstContract AguaLLevelSubstCalls.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLLevelSubstSecond.
Local Opaque invoke exec.
Theorem level_subst_second p fuel names levels s isMax a b name replacement signal final:
 lookup p "lh_mk"=Some exactTemporaryLevelAlloc->LevelSubstContract p fuel names levels->NameLevelState names levels(heap s)->nameScratchOpen names=false->
 RuntimeLevelRead levels(heap s)(locals s 6)(sourceSubst name replacement a)->RuntimeLevelRead levels(heap s)(locals s 5)b->
 FrontNameMeaning(heap s)(locals s 1)name->RuntimeLevelRead levels(heap s)(locals s 2)replacement->locals s 3=W(binaryTag isMax)->
 step p(exec p fuel)levelSubstSecond s=Ok(signal,final)->
 RuntimeLevelGrowth(heap s)(heap final)/\exists handle,signal=Returned[handle]/\RuntimeLevelRead levels(heap final)handle(sourceSubst name replacement(binarySource isMax a b)).
Proof.
 intros Lookup Recursive State Closed Left Right Target Replacement Tag Run.
 destruct(runtime_call_sequence p(exec p fuel)[7%nat]"lv_subst"[Var 5;Var 1;Var 2]_ s[locals s 5;locals s 1;locals s 2]signal final eq_refl Run)
 as[values[after[Call Tail]]].
 pose proof(@invoke_locals _ _ _ _ _ _ _ Call)as Locals.
 destruct(Recursive s(locals s 5)(locals s 1)(locals s 2)b name replacement values after State Closed Right Target Replacement Call)
 as[First[child[Values Read]]].
 pose proof(runtime_growth_shared _ _ _ _ State First)as After.
 pose proof(runtime_growth_read _ _ _ _ State First _ _ Left)as Retained.
 subst values;destruct after as[memory registers];cbn[locals heap]in Locals,First,After,Read,Retained,Tail;subst registers.
 destruct isMax;cbn[binaryTag]in Tag;cbn[binarySource sourceSubst UniverseCompare.subst].
 - assert(Words:levelNodeValues(NodeMax(locals s 6)child)=[locals(setLocs(AguaL.State memory(locals s))[7%nat][child])3;locals(setLocs(AguaL.State memory(locals s))[7%nat][child])6;locals(setLocs(AguaL.State memory(locals s))[7%nat][child])7]).
   { cbn[levelNodeValues setLocs setLoc locals Nat.eqb hd tl];rewrite Tag;reflexivity. }
   assert(Meaning:LevelNodeMeaning levels memory(NodeMax(locals s 6)child)(Syntax.LMax(sourceSubst name replacement a)(sourceSubst name replacement b)))by(exists(sourceSubst name replacement a),(sourceSubst name replacement b);auto).
   destruct(level_subst_allocate_node p fuel names levels(setLocs(AguaL.State memory(locals s))[7%nat][child])(NodeMax(locals s 6)child)_(signal)final Lookup After Words Meaning Tail)as[Second Result].
   split;[exact(runtime_growth_trans _ _ _ First Second)|exact Result].
 - assert(Words:levelNodeValues(NodeIMax(locals s 6)child)=[locals(setLocs(AguaL.State memory(locals s))[7%nat][child])3;locals(setLocs(AguaL.State memory(locals s))[7%nat][child])6;locals(setLocs(AguaL.State memory(locals s))[7%nat][child])7]).
   { cbn[levelNodeValues setLocs setLoc locals Nat.eqb hd tl];rewrite Tag;reflexivity. }
   assert(Meaning:LevelNodeMeaning levels memory(NodeIMax(locals s 6)child)(Syntax.LIMax(sourceSubst name replacement a)(sourceSubst name replacement b)))by(exists(sourceSubst name replacement a),(sourceSubst name replacement b);auto).
   destruct(level_subst_allocate_node p fuel names levels(setLocs(AguaL.State memory(locals s))[7%nat][child])(NodeIMax(locals s 6)child)_(signal)final Lookup After Words Meaning Tail)as[Second Result].
   split;[exact(runtime_growth_trans _ _ _ First Second)|exact Result].
Qed.
End AguaLLevelSubstSecond.
Print Assumptions AguaLLevelSubstSecond.level_subst_second.
