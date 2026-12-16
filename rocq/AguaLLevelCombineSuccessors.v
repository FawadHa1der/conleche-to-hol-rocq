(** The actual recursive successor branch composes one smaller lv_comb
    call and checked lh_mk allocation, retaining the earlier level heap. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import Syntax X64Words AguaL AguaLArenaNameLevelState AguaLArenaNameLevelInvariant AguaLArenaLevelGraph
 AguaLTemporaryLevelCode AguaLRuntimeLevelMeaning AguaLRuntimeLevelGrowth AguaLRuntimeLevelShape
 AguaLRuntimeLevelConstruction AguaLLevelCombineCode.
Import ListNotations X64Words AguaL AguaLArenaNameLevelState AguaLArenaNameLevelInvariant AguaLArenaLevelGraph
 AguaLTemporaryLevelCode AguaLRuntimeLevelMeaning AguaLRuntimeLevelGrowth AguaLRuntimeLevelShape
 AguaLRuntimeLevelConstruction AguaLLevelCombineCode.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLLevelCombineSuccessors.
Definition LevelCombineWith (valid : mem -> Prop) p fuel levels:=forall s left right a b returned final,
 valid (heap s)->RuntimeLevelRead levels(heap s)left a->RuntimeLevelRead levels(heap s)right b->
 invoke p(exec p fuel)"lv_comb"[left;right]s=Ok(returned,final)->
 RuntimeLevelGrowth(heap s)(heap final)/\exists handle,returned=[handle]/\RuntimeLevelRead levels(heap final)handle(Syntax.Level_combining a b).
Definition LevelCombineContract p fuel names levels :=
 LevelCombineWith (NameLevelState names levels) p fuel levels.
Definition LevelCombineContract_invariant p fuel names levels :=
 LevelCombineWith (NameLevelInvariant names levels) p fuel levels.
Local Opaque invoke exec.
Theorem level_combine_successors p fuel names levels s a b signal final:
 lookup p "lh_mk"=Some exactTemporaryLevelAlloc->LevelCombineContract_invariant p fuel names levels->NameLevelInvariant names levels(heap s)->
 RuntimeLevelRead levels(heap s)(locals s 3)a->RuntimeLevelRead levels(heap s)(locals s 6)b->
 step p(exec p fuel)levelCombineSuccessors s=Ok(signal,final)->
 RuntimeLevelGrowth(heap s)(heap final)/\exists handle,signal=Returned[handle]/\RuntimeLevelRead levels(heap final)handle(Syntax.LSucc(Syntax.Level_combining a b)).
Proof.
 intros Lookup Recursive State Left Right Run.
 unfold levelCombineSuccessors in Run;cbn[step evalArgs evalE bind]in Run.
 destruct(invoke p(exec p fuel)"lv_comb"[locals s 3;locals s 6]s)as[[values after]|error]eqn:Call;
 cbn[bind]in Run;[|discriminate Run].
 destruct(Recursive s(locals s 3)(locals s 6)a b values after State Left Right Call)as[First[child[Values Read]]].
 subst values;cbn[step evalArgs evalE bind setLocs setLoc locals Nat.eqb hd tl]in Run.
 pose proof(runtime_growth_shared_invariant names levels(heap s)(heap after)State First)as After.
 match type of Run with context[invoke ?program ?continuation "lh_mk" ?args ?state]=>
 destruct(invoke program continuation "lh_mk" args state)as[[values allocated]|error]eqn:Allocate
 end;cbn[bind]in Run;[|discriminate Run].
 assert(Meaning:LevelNodeMeaning levels(heap after)(NodeSucc child)(Syntax.LSucc(Syntax.Level_combining a b))).
 { exists(Syntax.Level_combining a b);auto. }
 destruct(runtime_allocate_meaning_invariant p fuel names levels(setLoc after 8 child)(NodeSucc child)(Syntax.LSucc(Syntax.Level_combining a b))values allocated Lookup After Meaning Allocate)
 as[Locals[Second[Stores[handle[Returned Result]]]]].
 subst values;cbn[step evalArgs evalE bind setLocs setLoc locals heap Nat.eqb hd tl]in Run.
 injection Run as Signal Final;subst signal final;cbn[heap];split.
 - exact(runtime_growth_trans _ _ _ First Second).
 - exists handle;auto.
Qed.
End AguaLLevelCombineSuccessors.
Print Assumptions AguaLLevelCombineSuccessors.level_combine_successors.
