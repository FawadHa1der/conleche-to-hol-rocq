(** Every accepted original lh_mk exposes its actual guards and all four
    checked writes. No caller supplies the temporary offset bound. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLBceState AguaLTemporaryLevelCode.
Import ListNotations X64Words X64CompilerBin AguaL AguaLBceState AguaLTemporaryLevelCode.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLTemporaryLevelAllocation.
Local Opaque U W add len64 ld64 set64 evalBin.
Theorem temporary_level_allocate p fuel s tag left right returned final:
 lookup p "lh_mk"=Some exactTemporaryLevelAlloc->
 invoke p(exec p fuel)"lh_mk"[tag;left;right]s=Ok(returned,final)->
 locals final=locals s/\exists top,returned=[add top(W 4294967296)]/\ld64(heap s)(tier0 1)(W 192)=Ok top/\
 evalBin BShr top(W 40)=W 0/\U(add top(W 2))<U(len64(heap s)(tier0 192))/\
 bound top(words(heap s)(tier0 192))=true/\bound(add top(W 1))(words(heap s)(tier0 192))=true/\
 bound(add top(W 2))(words(heap s)(tier0 192))=true/\bound(W 192)(words(heap s)(tier0 1))=true/\
 heap final=temporaryLevelMemory(heap s)top tag left right.
Proof.
 intros Lookup Run;destruct fuel as[|fuel];[unfold invoke in Run;rewrite Lookup in Run;discriminate|].
 unfold invoke in Run;rewrite Lookup in Run.
 cbn[exactTemporaryLevelAlloc body exec temporaryLevelAllocBody step evalC evalE evalCmp evalArgs bind locals localsInit nth heap setLoc setHeap Nat.eqb]in Run.
 destruct(ld64(heap s)(tier0 1)(W 192))as[top|error]eqn:Top;cbn[bind setLoc locals heap Nat.eqb]in Run;[|discriminate].
 destruct(eqb(evalBin BShr top(W 40))(W 0))eqn:Small;cbn[negb bind]in Run;[|discriminate].
 change(evalBin BAdd top(W 2))with(add top(W 2))in Run.
 destruct(U(len64(heap s)(tier0 192))<=?U(add top(W 2)))eqn:Room;cbn[bind]in Run;[discriminate|].
 cbn[setLoc locals heap localsInit nth Nat.eqb]in Run.
 destruct(bound top(words(heap s)(tier0 192)))eqn:First;cbn[bind setHeap setLoc locals heap localsInit nth Nat.eqb]in Run;[|discriminate].
 change(evalBin BAdd top(W 1))with(add top(W 1))in Run.
 destruct(bound(add top(W 1))(words(set64(heap s)(tier0 192)top tag)(tier0 192)))eqn:Second;cbn[bind setHeap setLoc locals heap localsInit nth Nat.eqb]in Run;[|discriminate].
 change(evalBin BAdd top(W 2))with(add top(W 2))in Run.
 destruct(bound(add top(W 2))(words(set64(set64(heap s)(tier0 192)top tag)(tier0 192)(add top(W 1))left)(tier0 192)))eqn:Third;cbn[bind setHeap setLoc locals heap localsInit nth Nat.eqb]in Run;[|discriminate].
 change(evalBin BAdd top(W 3))with(add top(W 3))in Run.
 destruct(bound(W 192)(words(set64(set64(set64(heap s)(tier0 192)top tag)(tier0 192)(add top(W 1))left)(tier0 192)(add top(W 2))right)(tier0 1)))eqn:Header;cbn[bind setHeap setLoc locals heap localsInit nth Nat.eqb]in Run;[|discriminate].
 change(evalBin BAdd top(W 4294967296))with(add top(W 4294967296))in Run.
 injection Run as Returned Final;subst returned final;split;[reflexivity|exists top].
 split;[reflexivity|split;[reflexivity|split;[apply eqb_spec;exact Small|split;[apply Z.leb_gt;exact Room|split;[exact First|]]]]].
 unfold bound in Second,Third,Header;repeat rewrite size_set64 in Second;repeat rewrite size_set64 in Third;repeat rewrite size_set64 in Header.
 split;[exact Second|split;[exact Third|split;[exact Header|reflexivity]]].
Qed.
End AguaLTemporaryLevelAllocation.
Print Assumptions AguaLTemporaryLevelAllocation.temporary_level_allocate.
