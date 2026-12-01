(** Original ROM copying preserves the complete retained frontend and all
    old rows, with allocation bounds derived from its successful checked copy. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaPool AguaLFrontStringWriteFrame
 AguaLFrontTenSourceState AguaLFrontEightSourceState AguaLFrontPoolAllocationState AguaLFrontParamPutRoom
 AguaLFrontFullDeclarationArena AguaLFrontInductiveWorkCode AguaLRomPoolMemory AguaLRomPutCode AguaLRomPutExecution.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaPool AguaLFrontStringWriteFrame
 AguaLFrontTenSourceState AguaLFrontEightSourceState AguaLFrontPoolAllocationState AguaLFrontParamPutRoom
 AguaLFrontFullDeclarationArena AguaLFrontInductiveWorkCode AguaLRomPoolMemory AguaLRomPutCode AguaLRomPutExecution.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLRomPutState.
Theorem rom_put_state names levels lists graph persistent scratch p name classes fuel s start count values final handles nameHandles levelHandles st:
 TenSourceState names levels lists graph persistent scratch(heap s)handles nameHandles levelHandles st->
 lookup p name=Some(exactRomPut classes)->
 invoke p(exec p fuel)name[start;count]s=Ok(values,final)->
 values=[poolTop(heap s)]/\locals final=locals s/\
 TenSourceState names levels lists graph persistent scratch(heap final)handles nameHandles levelHandles st/\
 StringWriteFrame(heap s)(heap final)/\U(poolTop(heap final))=U(poolTop(heap s))+U count.
Proof.
 intros Before Lookup Run.
 pose proof Before as[[Shared Pool Rest1 Rest2 Rest3 Rest4 Rest5 Rest6 Rest7 Rest8 Rest9 Rest10]Literals].
 destruct(rom_put_invoke p name classes fuel s start count values final Lookup Run)as[Values[Locals[Memory Room]]].
 destruct(rom_pool_allocation(heap s)(bytes(heap s)244)start count Pool Room)as[Frame[Prefix[Top[Unsigned PoolAfter]]]].
 rewrite <-Memory in Frame,Prefix,Top,Unsigned,PoolAfter.
 split;[exact Values|split;[exact Locals|split;[|exact(conj Frame Unsigned)]]].
 apply(pool_allocation_source names levels lists graph persistent scratch(heap s)(heap final)handles nameHandles levelHandles st Before Frame Prefix);[rewrite Unsigned;pose proof(U_range count);lia|exact PoolAfter].
Qed.
Theorem rom_put_resources names levels lists graph persistent scratch p name classes fuel s start count values final handles nameHandles levelHandles st declarations:
 TenSourceState names levels lists graph persistent scratch(heap s)handles nameHandles levelHandles st->
 ParamReady(heap s)->FullDeclarationArena levels(heap s)declarations->
 readWord(heap s)(tier0 1)(W 1)=W 0->WorkSmall(heap s)70->WorkSmall(heap s)71->
 lookup p name=Some(exactRomPut classes)->
 invoke p(exec p fuel)name[start;count]s=Ok(values,final)->
 ParamReady(heap final)/\FullDeclarationArena levels(heap final)declarations/\
 readWord(heap final)(tier0 1)(W 1)=W 0/\WorkSmall(heap final)70/\WorkSmall(heap final)71/\
 (forall array,bytes(heap final)array=bytes(heap s)array).
Proof.
 intros Before Ready Arena Flag Small70 Small71 Lookup Run.
 pose proof Before as[[Shared Pool Rest1 Rest2 Rest3 Rest4 Rest5 Rest6 Rest7 Rest8 Rest9 Rest10]Literals].
 destruct(rom_put_invoke p name classes fuel s start count values final Lookup Run)as[Values[Locals[Memory Room]]].
 destruct(rom_pool_allocation(heap s)(bytes(heap s)244)start count Pool Room)as[Frame[Prefix[Top[Unsigned PoolAfter]]]].
 rewrite <-Memory in Frame,Prefix,Top,Unsigned,PoolAfter.
 split;[exact(pool_allocation_parameters _ _ Frame Ready)|split].
 - eapply pool_allocation_declarations;try eassumption;rewrite Unsigned;pose proof(U_range count);lia.
 - split;[rewrite(string_frame_control _ _ Frame)by discriminate;exact Flag|split].
   + exact(pool_allocation_work _ _ 70 Frame Small70).
   + split;[exact(pool_allocation_work _ _ 71 Frame Small71)|exact(string_frame_bytes _ _ Frame)].
Qed.
End AguaLRomPutState.
Print Assumptions AguaLRomPutState.rom_put_state.
Print Assumptions AguaLRomPutState.rom_put_resources.
