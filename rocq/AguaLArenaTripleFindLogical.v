(** Actual successful triple lookup determines a logical hit or miss in
    the complete table relation, with collisions resolved by real field reads. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaSlots
 AguaLArenaTable AguaLArenaRelation AguaLArenaProbe AguaLArenaProbeOutcome AguaLArenaStoreProbe
 AguaLArenaTripleExprLayout AguaLArenaTripleFindCode AguaLArenaTripleFindReady AguaLArenaTripleFindInvoke.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaSlots
 AguaLArenaTable AguaLArenaRelation AguaLArenaProbe AguaLArenaProbeOutcome AguaLArenaStoreProbe
 AguaLArenaTripleExprLayout AguaLArenaTripleFindCode AguaLArenaTripleFindReady AguaLArenaTripleFindInvoke.
Unset Implicit Arguments.
Module AguaLArenaTripleFindLogical.
Definition TripleFindResult kind tier(rows:table(word*word*word)(handle ExprKind)word)key values:=
 (exists i j d,values=[W 1;i;j;d] /\find tripleEq rows key=Some(decode(makeHandle(constructorSchema(tripleExprConstructor kind))tier i)))\/
 (exists j d,values=[W 0;W 0;j;d] /\find tripleEq rows key=None).
Local Opaque U W.
Theorem triple_find_correct kind p name fuel state tier rows a b c values final:
 lookup p name=Some(exactTripleFind kind)->TripleTier kind(heap state)tier rows->
 TierLayout(constructorSchema(tripleExprConstructor kind))(heap state)tier->
 invoke p(exec p fuel)name[tier;a;b;c;fnvTriple a b c]state=Ok(values,final)->
 final=state /\TripleFindResult kind tier rows(a,b,c)values.
Proof.
 intros Lookup Rel Layout Run.
 destruct(triple_find_invoke kind p name fuel state tier a b c(fnvTriple a b c)values final Lookup Run)as[Values[State Nonempty]].
 split;[exact State|];change(values=tripleProbe kind(heap state)tier a b c)in Values.
 pose proof(probe_outcome(words(heap state)(tierA(tripleSlotArray kind)tier))(tripleMatch kind(heap state)tier a b c)false
 (fnvTriple a b c)(slotBase(heap state)tier)(slotCount(tripleSlotArray kind)(heap state)tier)
 (slotStart(tripleSlotArray kind)(heap state)tier)(home(fnvTriple a b c)(slotCount(tripleSlotArray kind)(heap state)tier))(W 0))as Outcome.
 change(ProbeOutcome(words(heap state)(tierA(tripleSlotArray kind)tier))(tripleMatch kind(heap state)tier a b c)false
 (fnvTriple a b c)(slotBase(heap state)tier)(slotCount(tripleSlotArray kind)(heap state)tier)
 (slotStart(tripleSlotArray kind)(heap state)tier)(tripleProbe kind(heap state)tier a b c))in Outcome;rewrite <-Values in Outcome.
 destruct Outcome as[Empty|[j[d[Bound[Miss|Hit]]]]];[contradiction| |].
 - destruct Miss as[Miss Free];right;exists j,d;split;[exact Miss|].
   eapply triple_probe_miss;[exact Rel|exact Layout|rewrite <-Values;exact Miss].
 - destruct Hit as[Hit Rest];left;eexists;exists j,d;split;[exact Hit|].
   eapply triple_probe_hit;[exact Rel|exact Layout|rewrite <-Values;exact Hit].
Qed.
End AguaLArenaTripleFindLogical.
Print Assumptions AguaLArenaTripleFindLogical.triple_find_correct.
