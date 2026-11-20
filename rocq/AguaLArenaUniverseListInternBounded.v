(** Actual intern_ls returns exactly the independent logical two-tier intern
    result and complete metadata store; no child invocation is assumed. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaWordInternModel
 AguaLArenaPoolReadback AguaLArenaUniverseListRecord AguaLArenaStringReadCode AguaLArenaUniverseListColumnStore
 AguaLArenaUniverseListReadModel AguaLArenaUniverseListMatchCode AguaLArenaUniverseListFindCode AguaLArenaUniverseListPushCode
 AguaLArenaUniverseListInternCode AguaLArenaUniverseListInternComplete AguaLArenaUniverseListInternModel AguaLArenaPool AguaLArenaUniverseListPoolBounded AguaLArenaUniverseListInternTailBounded.
Import ListNotations X64Words AguaL AguaLStage AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaWordInternModel
 AguaLArenaPoolReadback AguaLArenaUniverseListRecord AguaLArenaStringReadCode AguaLArenaUniverseListColumnStore
 AguaLArenaUniverseListReadModel AguaLArenaUniverseListMatchCode AguaLArenaUniverseListFindCode AguaLArenaUniverseListPushCode
 AguaLArenaUniverseListInternCode AguaLArenaUniverseListInternComplete AguaLArenaUniverseListInternModel AguaLArenaPool AguaLArenaUniverseListPoolBounded AguaLArenaUniverseListInternTailBounded.
Unset Implicit Arguments.
Open Scope Z_scope.
Module AguaLArenaUniverseListInternBounded.
Local Opaque U W universeListHash universeListParam.
Theorem universe_list_intern_body_bounded p fuel table hashName findName matchName eqName pushName pb sb s on persistent scratch r final:
 UniverseListColumns(heap s)on persistent scratch->UniverseListPoolBounded(heap s)->U(locals s 0)+U(locals s 1)<=U(poolTop(heap s))->
 lookup p hashName=Some exactLitHash->lookup p eqName=Some exactLimbsEq->lookup p matchName=Some(exactUniverseListMatch eqName)->
 lookup p findName=Some(exactUniverseListFind matchName)->lookup p pushName=Some(completeUniverseListPush table)->
 step p(exec p fuel)(universeListInternBody hashName findName pushName pb sb)s=Ok(r,final)->UniverseListPoolBounded(heap final).
Proof.
 intros Store Bounds Slice Hash Eq Match Find Push Run;cbn[universeListInternBody step]in Run.
 destruct(step p(exec p fuel)(universeListInternHash hashName)s)as[[sig mid]|err]eqn:H;cbn[bind]in Run;[|discriminate].
 destruct(universe_list_intern_hash p hashName fuel s sig mid Hash H)as[Signal Output];subst sig mid;cbn[bind]in Run.
 exact(universe_list_intern_tail_bounded p fuel table findName matchName eqName pushName pb sb(universeListInternHashState s)
 on persistent scratch r final eq_refl Store Bounds Slice Eq Match Find Push Run).
Qed.
Theorem universe_list_intern_bounded p fuel table name hashName findName matchName eqName pushName pb sb s o l on persistent scratch values final:
 UniverseListColumns(heap s)on persistent scratch->UniverseListPoolBounded(heap s)->U o+U l<=U(poolTop(heap s))->
 lookup p hashName=Some exactLitHash->lookup p eqName=Some exactLimbsEq->
 lookup p matchName=Some(exactUniverseListMatch eqName)->lookup p findName=Some(exactUniverseListFind matchName)->
 lookup p pushName=Some(completeUniverseListPush table)->lookup p name=Some(exactUniverseListIntern hashName findName pushName pb sb)->
 invoke p(exec p fuel)name[o;l]s=Ok(values,final)->UniverseListPoolBounded(heap final).
Proof.
 intros Store Bounds Slice Hash Eq Match Find Push Lookup Run.
 apply invoke_body with(fd:=exactUniverseListIntern hashName findName pushName pb sb)in Run;[|exact Lookup].
 destruct Run as[r[last[Body[Values Output]]]];destruct fuel as[|fuel];[discriminate|].
 change(step p(exec p fuel)(universeListInternBody hashName findName pushName pb sb)(State(heap s)(localsInit[o;l]))=Ok(r,last))in Body.
 pose proof(universe_list_intern_body_bounded p fuel table hashName findName matchName eqName pushName pb sb(State(heap s)(localsInit[o;l]))
 on persistent scratch r last Store Bounds Slice Hash Eq Match Find Push Body)as Bounded.
 subst final;exact Bounded.
Qed.
End AguaLArenaUniverseListInternBounded.
Print Assumptions AguaLArenaUniverseListInternBounded.universe_list_intern_bounded.
