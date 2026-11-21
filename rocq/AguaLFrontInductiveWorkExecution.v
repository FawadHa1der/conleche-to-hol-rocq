(** A successful original allocator invocation exposes the actual guards,
    old header, returned base and single physical header write. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLFrontInductiveWorkCode.
Import ListNotations X64Words X64CompilerBin AguaL AguaLFrontInductiveWorkCode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveWorkExecution.
Local Opaque U W word byte add sub len64 ld64 set64 bound.
Theorem work_alloc_success p fuel name array s size returned final:
 lookup p name=Some(exactWorkAlloc array)->
 invoke p(exec p fuel)name[size]s=Ok(returned,final)->
 locals final=locals s/\exists top,
 returned=[workAllocBase top]/\ld64(heap s)(tier0 array)(W 0)=Ok top/\
 U(len64(heap s)(tier0 array))<>0/\U(workAllocBase top)<=U(len64(heap s)(tier0 array))/\
 U size<=U(sub(len64(heap s)(tier0 array))(workAllocBase top))/\
 bound(W 0)(words(heap s)(tier0 array))=true/\heap final=workAllocMemory(heap s)array top size.
Proof.
 intros Lookup Run;destruct fuel as[|fuel];[unfold invoke in Run;rewrite Lookup in Run;discriminate|].
 unfold invoke in Run;rewrite Lookup in Run.
 cbn[exactWorkAlloc body exec workAllocBody step evalC evalE evalCmp evalArgs bind locals localsInit nth heap setLoc setHeap Nat.eqb]in Run.
 unfold X64Words.eqb in Run;change(U(W 0))with 0 in Run.
 destruct(U(len64(heap s)(tier0 array))=?0)eqn:Nonempty;cbn[bind heap locals setLoc localsInit nth Nat.eqb]in Run;[discriminate|].
 destruct(ld64(heap s)(tier0 array)(W 0))as[top|error]eqn:Top;cbn[bind setLoc locals heap Nat.eqb]in Run;[|discriminate].
 change(evalBin BAdd top(W 1))with(workAllocBase top)in Run.
 destruct(U(len64(heap s)(tier0 array))<?U(workAllocBase top))eqn:BaseRoom;cbn[bind heap locals setLoc localsInit nth Nat.eqb]in Run;[discriminate|].
 change(evalBin BSub(len64(heap s)(tier0 array))(workAllocBase top))with(sub(len64(heap s)(tier0 array))(workAllocBase top))in Run.
 cbn[localsInit nth]in Run.
 destruct(U(sub(len64(heap s)(tier0 array))(workAllocBase top))<?U size)eqn:SizeRoom;cbn[bind heap locals setLoc localsInit nth Nat.eqb]in Run;[discriminate|].
 change(evalBin BAdd(evalBin BSub(workAllocBase top)(W 1))size)with(workAllocTop top size)in Run.
 destruct(bound(W 0)(words(heap s)(tier0 array)))eqn:HeaderRoom;cbn[bind heap locals setHeap setLoc localsInit nth Nat.eqb]in Run;[|discriminate].
 injection Run as Returned Final;subst returned final;split;[reflexivity|exists top].
 split;[reflexivity|split;[reflexivity|split;[apply Z.eqb_neq;exact Nonempty|split;[apply Z.ltb_ge;exact BaseRoom|split;[apply Z.ltb_ge;exact SizeRoom|split;[reflexivity|reflexivity]]]]]].
Qed.
End AguaLFrontInductiveWorkExecution.
Print Assumptions AguaLFrontInductiveWorkExecution.work_alloc_success.
