(** Every complete literal interner branch preserves all allocated record slices. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaWordInternModel
 AguaLArenaPoolReadback AguaLArenaLiteralRawRecord AguaLArenaStringReadCode AguaLArenaLiteralRawRelation
 AguaLArenaLiteralRawRecord AguaLArenaLiteralReadCode AguaLArenaLiteralFindCode AguaLArenaLiteralPushCode
 AguaLArenaUniverseListInternCode AguaLArenaLiteralInternComplete AguaLArenaLiteralInternModel AguaLArenaPool AguaLArenaLiteralPoolBounded AguaLArenaLiteralInternTailBounded.
Import ListNotations X64Words AguaL AguaLStage AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaWordInternModel
 AguaLArenaPoolReadback AguaLArenaLiteralRawRecord AguaLArenaStringReadCode AguaLArenaLiteralRawRelation
 AguaLArenaLiteralRawRecord AguaLArenaLiteralReadCode AguaLArenaLiteralFindCode AguaLArenaLiteralPushCode
 AguaLArenaUniverseListInternCode AguaLArenaLiteralInternComplete AguaLArenaLiteralInternModel AguaLArenaPool AguaLArenaLiteralPoolBounded AguaLArenaLiteralInternTailBounded.
Unset Implicit Arguments.
Open Scope Z_scope.
Module AguaLArenaLiteralInternBounded.
Local Opaque U W literalRawHash.
Theorem literal_intern_body_bounded kind p fuel hashName findName matchName eqName pushName pb sb s on persistent scratch r final:
 LiteralRawStore(heap s)on persistent scratch->LiteralPoolBounded(heap s)->U(locals s 0)+U(locals s 1)<=U(poolTop(heap s))->
 lookup p hashName=Some exactLitHash->lookup p eqName=Some exactLimbsEq->lookup p matchName=Some(exactLiteralMatch kind eqName)->
 lookup p findName=Some(exactLiteralFind matchName)->lookup p pushName=Some(completeLiteralPush kind)->
 step p(exec p fuel)(universeListInternBody hashName findName pushName pb sb)s=Ok(r,final)->LiteralPoolBounded(heap final).
Proof.
 intros Store Bounds Slice Hash Eq Match Find Push Run;cbn[universeListInternBody step]in Run.
 destruct(step p(exec p fuel)(universeListInternHash hashName)s)as[[sig mid]|err]eqn:H;cbn[bind]in Run;[|discriminate].
 destruct(literal_intern_hash p hashName fuel s sig mid Hash H)as[Signal Output];subst sig mid;cbn[bind]in Run.
 exact(literal_intern_tail_bounded kind p fuel findName matchName eqName pushName pb sb(literalInternHashState s)
 on persistent scratch r final eq_refl Store Bounds Slice Eq Match Find Push Run).
Qed.
Theorem literal_intern_bounded kind p fuel name hashName findName matchName eqName pushName pb sb s o l on persistent scratch values final:
 LiteralRawStore(heap s)on persistent scratch->LiteralPoolBounded(heap s)->U o+U l<=U(poolTop(heap s))->
 lookup p hashName=Some exactLitHash->lookup p eqName=Some exactLimbsEq->
 lookup p matchName=Some(exactLiteralMatch kind eqName)->lookup p findName=Some(exactLiteralFind matchName)->
 lookup p pushName=Some(completeLiteralPush kind)->lookup p name=Some(exactUniverseListIntern hashName findName pushName pb sb)->
 invoke p(exec p fuel)name[o;l]s=Ok(values,final)->LiteralPoolBounded(heap final).
Proof.
 intros Store Bounds Slice Hash Eq Match Find Push Lookup Run.
 apply invoke_body with(fd:=exactUniverseListIntern hashName findName pushName pb sb)in Run;[|exact Lookup].
 destruct Run as[r[last[Body[Values Output]]]];destruct fuel as[|fuel];[discriminate|].
 change(step p(exec p fuel)(universeListInternBody hashName findName pushName pb sb)(State(heap s)(localsInit[o;l]))=Ok(r,last))in Body.
 pose proof(literal_intern_body_bounded kind p fuel hashName findName matchName eqName pushName pb sb(State(heap s)(localsInit[o;l]))
 on persistent scratch r last Store Bounds Slice Hash Eq Match Find Push Body)as Bounded.
 subst final;exact Bounded.
Qed.
End AguaLArenaLiteralInternBounded.
Print Assumptions AguaLArenaLiteralInternBounded.literal_intern_bounded.
