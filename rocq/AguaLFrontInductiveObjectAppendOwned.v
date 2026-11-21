(** The actual object-list append hands the recursive object parser a fresh
    owned block with initialized optional flags and retained earlier words. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLWordStoreFrame AguaLFirstCallAccepted
 AguaLFrontInductiveWorkCode AguaLFrontInductiveWorkBlock AguaLFrontInductiveFieldAllocCode
 AguaLFrontInductiveFieldAllocExecution AguaLFrontInductiveSizeCode AguaLFrontInductiveObjectListCode
 AguaLFrontInductiveObjectListFlags AguaLFrontInductiveObjectFlagsOwned AguaLFrontInductiveObjectListAppend.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLWordStoreFrame AguaLFirstCallAccepted
 AguaLFrontInductiveWorkCode AguaLFrontInductiveWorkBlock AguaLFrontInductiveFieldAllocCode
 AguaLFrontInductiveFieldAllocExecution AguaLFrontInductiveSizeCode AguaLFrontInductiveObjectListCode
 AguaLFrontInductiveObjectListFlags AguaLFrontInductiveObjectFlagsOwned AguaLFrontInductiveObjectListAppend.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveObjectAppendOwned.
Local Opaque U W add.
Theorem ind_object_append_owned p fuel s signal final:
 lookup p "fld_alloc"=Some(exactIndFieldAlloc "ifr_alloc" "ifl_alloc")->
 lookup p "ifr_alloc"=Some(exactWorkAlloc 70)->lookup p "ifl_alloc"=Some(exactWorkAlloc 71)->
 WorkReady(heap s)(indFieldAllocArray(locals s 1))->locals s 8=indSizeValue(locals s 1)->
 step p(exec p fuel)indObjectListAppend s=Ok(signal,final)->
 signal=Normal/\exists remaining block allocated values after,
 fuel=Datatypes.S remaining/\
 invoke p(exec p fuel)"fld_alloc"[locals s 1;indSizeValue(locals s 1)]s=Ok([block],allocated)/\
 let prepared:=indObjectFlagsMemory(heap allocated)(locals s 1)block in
 invoke p(exec p fuel)"ind_obj"[locals s 2;locals s 1;block](State prepared(locals s))=Ok(values,after)/\
 U block=U(readWord(heap s)(tier0(indFieldAllocArray(locals s 1)))(W 0))+1/\
 WorkReady prepared(indFieldAllocArray(locals s 1))/\
 WorkBlock prepared(indFieldAllocArray(locals s 1))block(indSizeValue(locals s 1))/\
 U(readWord prepared(tier0(indFieldAllocArray(locals s 1)))(W 0))=
 U(readWord(heap s)(tier0(indFieldAllocArray(locals s 1)))(W 0))+U(indSizeValue(locals s 1))/\
 WordStoreFrame[indFieldAllocArray(locals s 1)](heap s)prepared/\
 WorkPrefix(heap s)prepared(indFieldAllocArray(locals s 1))(readWord(heap s)(tier0(indFieldAllocArray(locals s 1)))(W 0))/\
 (eqb(locals s 1)(W 1)=true->readWord prepared(tier0 70)(add block(W 6))=W 0/\readWord prepared(tier0 70)(add block(W 8))=W 0)/\
 U(locals s 2)<U(hd(W 0)values)/\
 final=setLoc(setLoc(setLoc(setLoc(State(heap after)(locals s))7 block)6(hd(W 0)values))4(add(locals s 4)(W 1)))2(hd(W 0)values).
Proof.
 intros AllocateCode Records Lists Ready Size Run.
 destruct(ind_object_list_append p(exec p fuel)s signal final Run)as[Signal Appended].
 destruct Appended as[allocatedValues[allocated[values[after[Allocate[Object[Progress Final]]]]]]].
 rewrite Size in Allocate;destruct fuel as[|remaining].
 - exfalso;exact(invoke_zero_rejected _ _ _ _ _ _ Allocate).
 - destruct(ind_field_alloc_execution p remaining "fld_alloc" "ifr_alloc" "ifl_alloc" s(locals s 1)(indSizeValue(locals s 1))
   allocatedValues allocated AllocateCode Records Lists Ready Allocate)
   as(AllocatedLocals & block & Values & Fresh & Header & AllocatedReady & AllocatedBlock & AllocatedFrame & AllocatedPrefix).
   subst allocatedValues;cbn[hd]in Object,Final.
   destruct(ind_object_flags_owned(heap allocated)(locals s 1)block AllocatedReady AllocatedBlock)
   as(PreparedReady & PreparedBlock & PreparedHeader & PreparedFrame & Outside & Flags).
   split;[exact Signal|exists remaining,block,allocated,values,after].
   split;[reflexivity|split;[exact Allocate|cbn zeta]].
   split;[exact Object|split;[exact Fresh|split;[exact PreparedReady|split;[exact PreparedBlock|split]]]].
   + rewrite PreparedHeader;exact Header.
   + split;[eapply word_store_trans;[exact AllocatedFrame|exact PreparedFrame]|split].
     * intros index Bound;rewrite Outside;[apply AllocatedPrefix;exact Bound|left;lia].
     * split;[exact Flags|split;assumption].
Qed.
End AguaLFrontInductiveObjectAppendOwned.
Print Assumptions AguaLFrontInductiveObjectAppendOwned.ind_object_append_owned.
