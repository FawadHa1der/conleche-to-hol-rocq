(** Actual sort interning after a miss or scratch-key skip derives the full
    constructor-and-column footprint from its real push or scratch branch. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaRelation
 AguaLArenaKeyedProbe AguaLArenaFindRenaming AguaLArenaGrowHash AguaLArenaWordAppend AguaLArenaWordInternCode
 AguaLArenaWordInternControl AguaLArenaLevelColumnPushInvoke AguaLArenaExtraConstructorFrame
 AguaLArenaSortPushProtected AguaLArenaSortScratchProtected.
Import ListNotations X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaRelation
 AguaLArenaKeyedProbe AguaLArenaFindRenaming AguaLArenaGrowHash AguaLArenaWordAppend AguaLArenaWordInternCode
 AguaLArenaWordInternControl AguaLArenaLevelColumnPushInvoke AguaLArenaExtraConstructorFrame
 AguaLArenaSortPushProtected AguaLArenaSortScratchProtected.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaSortAfterMissProtected.
Local Opaque U W keyedProbe.
Theorem sort_after_miss_protected p fuel table findName pushName pb sb s on persistent scratch r final:
 locals s 1=fnvWord(locals s 0)->WordStore word ExprKind(constructorSchema CSort)fnvWord(heap s)on persistent scratch->
 lookup p findName=Some(exactKeyedFind 17 1)->
 lookup p pushName=Some(completeLevelColumnPush(constructorSchema CSort)59 table)->
 (on=false->exists d,keyedProbe 17(heap s)(W 0)(fnvWord(locals s 0))(locals s 0)=[W 0;W 0;locals s 5;d])->
 step p(exec p fuel)(Seq(Ite wordOpen(wordScratch findName pushName sb)Skip)
 (Seq(wordPushCall pushName(W 0))(wordReturn pb)))s=Ok(r,final)->
 exists value,r=Returned[value] /\ ExtraConstructorFrame CSort 59(heap s)(heap final).
Proof.
 intros Hash Store Find Push Probe Run;pose proof Store as[_[Open[_[_[Layout Rest]]]]].
 cbn[step]in Run;destruct(evalC wordOpen s)as[opened|err]eqn:Opened;cbn[bind]in Run;[|discriminate].
 assert(On:opened=on)by(apply word_open_read with(s:=s);assumption);subst opened;destruct on.
 - destruct(step p(exec p fuel)(wordScratch findName pushName sb)s)as[[signal after]|err]eqn:Branch;cbn[bind]in Run;[|discriminate].
   destruct(sort_scratch_protected p fuel table findName pushName sb s persistent scratch signal after Hash Store Find Push Branch)
   as[value[Signal Frame]];subst signal;injection Run as Signal Output;subst r final;exists value;exact(conj eq_refl Frame).
 - cbn[step bind]in Run;destruct(step p(exec p fuel)(wordPushCall pushName(W 0))s)as[[signal after]|err]eqn:Allocated;
   cbn[bind]in Run;[|discriminate].
   destruct(Probe eq_refl)as[d Miss].
   destruct(sort_push_call_protected p pushName fuel table s(W 0)d signal after ltac:(change(0<2);reflexivity)Layout Miss Push Allocated)
   as[Signal Frame];subst signal;rewrite word_return in Run;injection Run as Signal Output;subst r final.
   exists(add pb(locals after 4));exact(conj eq_refl Frame).
Qed.
End AguaLArenaSortAfterMissProtected.
Print Assumptions AguaLArenaSortAfterMissProtected.sort_after_miss_protected.
