(** A successful original allocator invocation exposes the actual guards,
    old header, returned base and single physical header write. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLFrontInductiveAllocCode.
Import ListNotations X64Words X64CompilerBin AguaL AguaLFrontInductiveAllocCode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveAllocExecution.
Local Opaque U W word byte add sub len64 ld64 set64 bound.
Theorem inductive_alloc_success p fuel name s size returned final:
 lookup p name=Some exactInductiveAlloc->
 invoke p(exec p fuel)name[size]s=Ok(returned,final)->
 locals final=locals s/\exists top,
 returned=[inductiveAllocBase top]/\ld64(heap s)(tier0 68)(W 0)=Ok top/\
 U(len64(heap s)(tier0 68))<>0/\U(inductiveAllocBase top)<=U(len64(heap s)(tier0 68))/\
 U size<=U(sub(len64(heap s)(tier0 68))(inductiveAllocBase top))/\
 bound(W 0)(words(heap s)(tier0 68))=true/\heap final=inductiveAllocMemory(heap s)top size.
Proof.
 intros Lookup Run;destruct fuel as[|fuel];[unfold invoke in Run;rewrite Lookup in Run;discriminate|].
 unfold invoke in Run;rewrite Lookup in Run.
 cbn[exactInductiveAlloc body exec inductiveAllocBody step evalC evalE evalCmp evalArgs bind locals localsInit nth heap setLoc setHeap Nat.eqb]in Run.
 unfold X64Words.eqb in Run;change(U(W 0))with 0 in Run.
 destruct(U(len64(heap s)(tier0 68))=?0)eqn:Nonempty;cbn[bind heap locals setLoc localsInit nth Nat.eqb]in Run;[discriminate|].
 destruct(ld64(heap s)(tier0 68)(W 0))as[top|error]eqn:Top;cbn[bind setLoc locals heap Nat.eqb]in Run;[|discriminate].
 change(evalBin BAdd top(W 1))with(inductiveAllocBase top)in Run.
 destruct(U(len64(heap s)(tier0 68))<?U(inductiveAllocBase top))eqn:BaseRoom;cbn[bind heap locals setLoc localsInit nth Nat.eqb]in Run;[discriminate|].
 change(evalBin BSub(len64(heap s)(tier0 68))(inductiveAllocBase top))with(sub(len64(heap s)(tier0 68))(inductiveAllocBase top))in Run.
 cbn[localsInit nth]in Run.
 destruct(U(sub(len64(heap s)(tier0 68))(inductiveAllocBase top))<?U size)eqn:SizeRoom;cbn[bind heap locals setLoc localsInit nth Nat.eqb]in Run;[discriminate|].
 change(evalBin BAdd(evalBin BSub(inductiveAllocBase top)(W 1))size)with(inductiveAllocTop top size)in Run.
 destruct(bound(W 0)(words(heap s)(tier0 68)))eqn:HeaderRoom;cbn[bind heap locals setHeap setLoc localsInit nth Nat.eqb]in Run;[|discriminate].
 injection Run as Returned Final;subst returned final;split;[reflexivity|exists top].
 split;[reflexivity|split;[reflexivity|split;[apply Z.eqb_neq;exact Nonempty|split;[apply Z.ltb_ge;exact BaseRoom|split;[apply Z.ltb_ge;exact SizeRoom|split;[reflexivity|reflexivity]]]]]].
Qed.
End AguaLFrontInductiveAllocExecution.
Print Assumptions AguaLFrontInductiveAllocExecution.inductive_alloc_success.
