(** The actual sort interner's conditional persistent lookup is retained.
    Scratch-child skip, both hits, allocation and real rehash all preserve
    every location outside its record/slot/derived-column footprint. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaRelation
 AguaLArenaWordFind AguaLArenaKeyedProbe AguaLArenaFindRenaming AguaLArenaGrowHash AguaLArenaWordAppend
 AguaLArenaWordInternCode AguaLArenaWordInternControl AguaLArenaWordInternFind AguaLArenaLevelColumnPushInvoke
 AguaLArenaSortInternCode AguaLArenaSortInternPrepare AguaLArenaExtraConstructorFrame AguaLArenaSortAfterMissProtected.
Import ListNotations X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaRelation
 AguaLArenaWordFind AguaLArenaKeyedProbe AguaLArenaFindRenaming AguaLArenaGrowHash AguaLArenaWordAppend
 AguaLArenaWordInternCode AguaLArenaWordInternControl AguaLArenaWordInternFind AguaLArenaLevelColumnPushInvoke
 AguaLArenaSortInternCode AguaLArenaSortInternPrepare AguaLArenaExtraConstructorFrame AguaLArenaSortAfterMissProtected.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaSortInternProtected.
Local Opaque U W keyedProbe eqb.
Theorem sort_tail_protected p fuel table findName pushName pb sb s (on:bool) persistent scratch r final:
 locals s 1=fnvWord(locals s 0)->locals s 2=(if on then sortSkip(locals s 0)else W 0)->
 WordStore word ExprKind(constructorSchema CSort)fnvWord(heap s)on persistent scratch->
 lookup p findName=Some(exactKeyedFind 17 1)->
 lookup p pushName=Some(completeLevelColumnPush(constructorSchema CSort)59 table)->
 step p(exec p fuel)(sortInternTail findName pushName pb sb)s=Ok(r,final)->
 exists value,r=Returned[value] /\ ExtraConstructorFrame CSort 59(heap s)(heap final).
Proof.
 intros Hash Skip Store Find Push Run;pose proof Store as[_[_[Persistent[Scratch[Layout0 Layout1]]]]].
 unfold sortInternTail in Run;cbn[step evalC evalCmp evalE bind]in Run.
 destruct(eqb(locals s 2)(W 0))eqn:Select;cbn[step bind]in Run.
 - destruct(step p(exec p fuel)(wordFindCall findName(W 0))s)as[[signal mid]|err]eqn:Call;cbn[bind]in Run;[|discriminate].
   destruct(word_find_call word ExprKind(constructorSchema CSort)p fuel findName(W 0)s persistent signal mid Hash Find Persistent Layout0 Call)
   as[values[Signal[Output[Probe Result]]]];subst signal mid.
   destruct Result as[[i[j[d[Values Found]]]]|[j[d[Values Missing]]]];rewrite Values in Run,Probe.
   + rewrite word_hit_one in Run by reflexivity;cbn[bind]in Run;injection Run as Signal Output;subst r final.
     exists(add pb i);split;[reflexivity|apply extra_frame_refl].
   + rewrite word_hit_zero in Run by reflexivity;cbn[bind]in Run.
     set(ready:=setLocs s[3%nat;4%nat;5%nat;6%nat][W 0;W 0;j;d])in *.
     apply(sort_after_miss_protected p fuel table findName pushName pb sb ready on persistent scratch r final Hash Store Find Push).
     * intro Closed;exists d;symmetry;exact Probe.
     * exact Run.
 - apply(sort_after_miss_protected p fuel table findName pushName pb sb s on persistent scratch r final Hash Store Find Push).
   + intro Closed;subst on;rewrite Skip,X64Words.eqb_refl in Select;discriminate.
   + exact Run.
Qed.
Theorem sort_intern_protected p fuel table findName pushName pb sb s on persistent scratch r final:
 WordStore word ExprKind(constructorSchema CSort)fnvWord(heap s)on persistent scratch->
 lookup p findName=Some(exactKeyedFind 17 1)->
 lookup p pushName=Some(completeLevelColumnPush(constructorSchema CSort)59 table)->
 step p(exec p fuel)(sortInternBody findName pushName pb sb)s=Ok(r,final)->
 exists value,r=Returned[value] /\ ExtraConstructorFrame CSort 59(heap s)(heap final).
Proof.
 intros Store Find Push Run;pose proof Store as[_[Open Rest]].
 pose proof(sort_intern_prepare p(exec p fuel)findName pushName pb sb s on r final Open Run)as Tail.
 destruct on.
 - exact(sort_tail_protected p fuel table findName pushName pb sb(sortPrepared s true)true persistent scratch r final eq_refl eq_refl Store Find Push Tail).
 - exact(sort_tail_protected p fuel table findName pushName pb sb(sortPrepared s false)false persistent scratch r final eq_refl eq_refl Store Find Push Tail).
Qed.
End AguaLArenaSortInternProtected.
Print Assumptions AguaLArenaSortInternProtected.sort_intern_protected.
