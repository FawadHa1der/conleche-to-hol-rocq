(** Full packed-pair interning has the actual constructor footprint and restores
    every caller local, including both growth paths and persistent skips. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
 AguaLArenaFindRenaming AguaLArenaGrowHash AguaLArenaPairFields AguaLArenaPairContracts AguaLArenaPackedPushInvoke
 AguaLArenaPackedInternCode AguaLArenaPackedInternProtected AguaLArenaProtectedObservations.
Import ListNotations X64Words AguaL AguaLStage AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
 AguaLArenaFindRenaming AguaLArenaGrowHash AguaLArenaPairFields AguaLArenaPairContracts AguaLArenaPackedPushInvoke
 AguaLArenaPackedInternCode AguaLArenaPackedInternProtected AguaLArenaProtectedObservations.
Unset Implicit Arguments.
Module AguaLArenaPackedInternCallProtected.
Local Opaque U W.
Theorem packed_intern_call_protected D kind c p fuel name findName pushName pb sb state a b on persistent scratch values final:
 recordWidth(constructorSchema c)=W 1->
 PairStore D kind(constructorSchema c)(packedFieldLow(constructorSchema c))(packedFieldHigh(constructorSchema c))fnvPair
 (heap state)on persistent scratch->
 lookup p findName=Some(exactKeyedFind(slotArray(constructorSchema c))2)->
 lookup p pushName=Some(completePackedPush(constructorSchema c))->
 lookup p name=Some(exactPackedIntern findName pushName pb sb)->
 invoke p(exec p fuel)name[a;b]state=Ok(values,final)->
 locals final=locals state /\ ConstructorFrame c(heap state)(heap final).
Proof.
 intros Width Store Find Push Lookup Run;apply invoke_body with(fd:=exactPackedIntern findName pushName pb sb)in Run;[|exact Lookup].
 destruct Run as[r[last[Body[Values Output]]]];destruct fuel as[|fuel];[discriminate|].
 change(step p(exec p fuel)(packedInternBody findName pushName pb sb)(State(heap state)(localsInit[a;b]))=Ok(r,last))in Body.
 destruct(packed_intern_body_protected D kind c p fuel findName pushName pb sb(State(heap state)(localsInit[a;b]))
 on persistent scratch r last Width Store Find Push Body)as[A[B[value[Signal Frame]]]].
 subst final;exact(conj eq_refl Frame).
Qed.
End AguaLArenaPackedInternCallProtected.
Print Assumptions AguaLArenaPackedInternCallProtected.packed_intern_call_protected.
