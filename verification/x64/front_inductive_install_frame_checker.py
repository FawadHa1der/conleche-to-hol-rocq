#!/usr/bin/env python3
"""Bind original inductive installation loops to closed physical range-preservation proofs."""
import argparse,hashlib
from pathlib import Path
from embed_checker import read_program
from grow_clear_checker import ROOT,SOURCE_SHA
TEXT=r'''
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLArenaMemory ScanTypes AguaLWordStoreFrame AguaLFrontParamPutRoom AguaLFrontUtf8State
 AguaLFrontTenSourceState AguaLFrontDeclSourceState AguaLFrontInductivePermanentFrame AguaLFrontInductivePermanentOwnership AguaLFrontInductivePermanentAppend
 AguaLFrontInductiveTypeVector AguaLFrontInductiveCtorVector AguaLFrontInductiveRecVector AguaLFrontInductiveRecLimits
 AguaLFrontInductiveOrderMemory AguaLFrontInductiveOrderResult AguaLFrontInductiveRecTraversalSource AguaLFrontIdGet
 AguaLFrontInductiveInstallCode AguaLFrontInductiveInstallCalls AguaLFrontInductiveInstallGuards AguaLFrontInductiveInstallInputs AguaLFrontInductiveInstallRange AguaLFrontInductiveInstallLoopFrame
 AguaCheckerSourceProgram AguaCheckerFrontInductiveTypeInstallAppend AguaCheckerFrontInductiveCtorInstallAppend AguaCheckerFrontInductiveRecInstallAppend @PARTS@.
Import ListNotations X64Words X64CompilerBin AguaL AguaLArenaMemory ScanTypes AguaLWordStoreFrame AguaLFrontParamPutRoom AguaLFrontUtf8State
 AguaLFrontTenSourceState AguaLFrontDeclSourceState AguaLFrontInductivePermanentFrame AguaLFrontInductivePermanentOwnership AguaLFrontInductivePermanentAppend
 AguaLFrontInductiveTypeVector AguaLFrontInductiveCtorVector AguaLFrontInductiveRecVector AguaLFrontInductiveRecLimits
 AguaLFrontInductiveOrderMemory AguaLFrontInductiveOrderResult AguaLFrontInductiveRecTraversalSource AguaLFrontIdGet
 AguaLFrontInductiveInstallCode AguaLFrontInductiveInstallCalls AguaLFrontInductiveInstallGuards AguaLFrontInductiveInstallInputs AguaLFrontInductiveInstallRange AguaLFrontInductiveInstallLoopFrame.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Theorem checker_inst_types_definition:AguaCheckerSourceFn@TYPES@=exactInstTypes.
Proof. vm_compute;reflexivity. Qed.
Theorem checker_inst_types_lookup:lookup AguaCheckerSourceProgram "inst_types"=Some exactInstTypes.
Proof. rewrite <-checker_inst_types_definition;vm_compute;reflexivity. Qed.
Theorem checker_inst_ctors_definition:AguaCheckerSourceFn@CTORS@=exactInstCtors.
Proof. vm_compute;reflexivity. Qed.
Theorem checker_inst_ctors_lookup:lookup AguaCheckerSourceProgram "inst_ctors"=Some exactInstCtors.
Proof. rewrite <-checker_inst_ctors_definition;vm_compute;reflexivity. Qed.
Theorem checker_inst_recs_definition:AguaCheckerSourceFn@RECS@=exactInstRecs.
Proof. vm_compute;reflexivity. Qed.
Theorem checker_inst_recs_lookup:lookup AguaCheckerSourceProgram "inst_recs"=Some exactInstRecs.
Proof. rewrite <-checker_inst_recs_definition;vm_compute;reflexivity. Qed.
Theorem checker_install_ind_d_definition:AguaCheckerSourceFn@INSTALL@=exactInstallInd.
Proof. vm_compute;reflexivity. Qed.
Theorem checker_install_ind_d_lookup:lookup AguaCheckerSourceProgram "install_ind_d"=Some exactInstallInd.
Proof. rewrite <-checker_install_ind_d_definition;vm_compute;reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram exec invoke U W add.
Theorem checker_inst_types_frame names levels lists graph persistent scratch fuel s destination source records index returned final handles nameHandles levelHandles raw rich:
 TenSourceState names levels lists graph persistent scratch(heap s)handles nameHandles levelHandles raw->Utf8State raw rich->
 Z.of_nat(List.length(AguaL.bytes(heap s)243))<wordModulus->TypeVector(heap s)source records->
 Z.of_nat(List.length records)<wordModulus->(index<=List.length records)%nat->PermanentOwned(heap s)destination(W(Z.of_nat(List.length records)))->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"inst_types"[destination;source;W(Z.of_nat(List.length records));W(Z.of_nat index)]s=Ok(returned,final)->
 returned=[W 0]/\locals final=locals s/\TenSourceState names levels lists graph persistent scratch(heap final)handles nameHandles levelHandles raw/\
 TypeVector(heap final)source records/\InstallRangeFrame(heap s)(heap final)destination(W(Z.of_nat(List.length records)))index.
Proof.
 intros State Utf8 Size Vector CountBound Index Owned Run.
 set(Inv:=fun m=>TenSourceState names levels lists graph persistent scratch m handles nameHandles levelHandles raw/\TypeVector m source records/\Z.of_nat(List.length(AguaL.bytes m 243))<wordModulus).
 assert(Framed:forall m after,WordStoreFrame[68]%nat m after->Inv m->Inv after).
 { intros m after Frame[Before[Records Bytes]];split.
   - eapply decl_source_state;try exact Before;try reflexivity;apply permanent_declaration_frame;exact Frame.
   - split;[eapply install_type_vector;[exact Frame|exact Records]|rewrite(word_store_bytes _ _ _ Frame);exact Bytes]. }
 assert(Element:forall k start input values after position,Inv(heap start)->ParamReady(heap start)->locals start 1=source->locals start 3=W(Z.of_nat position)->(position<List.length records)%nat->
   evalE installRecordAddress start=Ok input->invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram k)"ind_type"[input]start=Ok(values,after)->PermanentAppended(heap start)(heap after)).
 { intros k start input values after position[Before[Records Bytes]]Ready Source At Inside Input Call.
   destruct(nth_error records position)as[record|]eqn:Found;[|apply nth_error_None in Found;lia].
   destruct(Records position record Found)as[RecordOwned Stored].
   cbn[installRecordAddress evalE evalBin bind]in Input;rewrite Source,At,type_address_word in Input;injection Input as Pointer;subst input.
   destruct(checker_inductive_type_install_append names levels lists graph persistent scratch k start(typeAddress source position)record values after handles nameHandles levelHandles raw rich Ready Before Utf8 Bytes Stored Call)as(q&decoded&Returned&Locals&ResultOwned&After&Decoded&Meaning&Appended);exact Appended. }
 destruct(install_vector_frame AguaCheckerSourceProgram "inst_types" "ind_type" installRecordAddress checker_inst_types_lookup source(List.length records)Inv Framed Element fuel s destination index returned final CountBound Index ltac:(split;[exact State|split;assumption])Owned Run)
 as[Returned[Locals[[After[Records Bytes]]Frame]]].
 split;[exact Returned|split;[exact Locals|split;[exact After|split;assumption]]].
Qed.
Print Assumptions checker_inst_types_frame.

Theorem checker_inst_recs_frame names levels lists graph persistent scratch fuel s destination source records index returned final handles nameHandles levelHandles raw rich:
 TenSourceState names levels lists graph persistent scratch(heap s)handles nameHandles levelHandles raw->Utf8State raw rich->
 Z.of_nat(List.length(AguaL.bytes(heap s)243))<wordModulus->RecVector(heap s)source records->Forall RecLimits records->
 Z.of_nat(List.length records)<wordModulus->(index<=List.length records)%nat->PermanentOwned(heap s)destination(W(Z.of_nat(List.length records)))->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"inst_recs"[destination;source;W(Z.of_nat(List.length records));W(Z.of_nat index)]s=Ok(returned,final)->
 returned=[W 0]/\locals final=locals s/\TenSourceState names levels lists graph persistent scratch(heap final)handles nameHandles levelHandles raw/\
 RecVector(heap final)source records/\InstallRangeFrame(heap s)(heap final)destination(W(Z.of_nat(List.length records)))index.
Proof.
 intros State Utf8 Size Vector Limits CountBound Index Owned Run.
 set(Inv:=fun m=>TenSourceState names levels lists graph persistent scratch m handles nameHandles levelHandles raw/\RecVector m source records/\Z.of_nat(List.length(AguaL.bytes m 243))<wordModulus).
 assert(Framed:forall m after,WordStoreFrame[68]%nat m after->Inv m->Inv after).
 { intros m after Frame[Before[Records Bytes]];split.
   - eapply decl_source_state;try exact Before;try reflexivity;apply permanent_declaration_frame;exact Frame.
   - split;[eapply install_rec_vector;[exact Frame|exact Records]|rewrite(word_store_bytes _ _ _ Frame);exact Bytes]. }
 assert(Element:forall k start input values after position,Inv(heap start)->ParamReady(heap start)->locals start 1=source->locals start 3=W(Z.of_nat position)->(position<List.length records)%nat->
   evalE installRecordAddress start=Ok input->invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram k)"ind_rec"[input]start=Ok(values,after)->PermanentAppended(heap start)(heap after)).
 { intros k start input values after position[Before[Records Bytes]]Ready Source At Inside Input Call.
   destruct(nth_error records position)as[record|]eqn:Found;[|apply nth_error_None in Found;lia].
   destruct(Records position record Found)as[RecordOwned Stored].
   cbn[installRecordAddress evalE evalBin bind]in Input;rewrite Source,At,rec_address_word in Input;injection Input as Pointer;subst input.
   assert(RecordLimits:RecLimits record).
   { rewrite Forall_forall in Limits;apply Limits;eapply nth_error_In;exact Found. }
   destruct(checker_inductive_rec_install_append names levels lists graph persistent scratch k start(recAddress source position)record values after handles nameHandles levelHandles raw rich Ready Before Utf8 Bytes Stored RecordLimits Call)as(q&decoded&rules&Returned&Locals&ResultOwned&After&Rules&Decoded&Meaning&Appended);exact Appended. }
 destruct(install_vector_frame AguaCheckerSourceProgram "inst_recs" "ind_rec" installRecordAddress checker_inst_recs_lookup source(List.length records)Inv Framed Element fuel s destination index returned final CountBound Index ltac:(split;[exact State|split;assumption])Owned Run)
 as[Returned[Locals[[After[Records Bytes]]Frame]]].
 split;[exact Returned|split;[exact Locals|split;[exact After|split;assumption]]].
Qed.
Print Assumptions checker_inst_recs_frame.

Theorem checker_inst_ctors_frame names levels lists graph persistent scratch fuel s destination source ctorBase records pointers ordered index returned final handles nameHandles levelHandles raw rich:
 TenSourceState names levels lists graph persistent scratch(heap s)handles nameHandles levelHandles raw->Utf8State raw rich->
 Z.of_nat(List.length(AguaL.bytes(heap s)243))<wordModulus->CtorVector(heap s)ctorBase records->OrderPrefix(heap s)source pointers->
 Forall2(CtorPointer ctorBase records)pointers ordered->
 Z.of_nat(List.length ordered)<wordModulus->(index<=List.length ordered)%nat->PermanentOwned(heap s)destination(W(Z.of_nat(List.length ordered)))->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"inst_ctors"[destination;source;W(Z.of_nat(List.length ordered));W(Z.of_nat index)]s=Ok(returned,final)->
 returned=[W 0]/\locals final=locals s/\TenSourceState names levels lists graph persistent scratch(heap final)handles nameHandles levelHandles raw/\
 CtorVector(heap final)ctorBase records/\OrderPrefix(heap final)source pointers/\InstallRangeFrame(heap s)(heap final)destination(W(Z.of_nat(List.length ordered)))index.
Proof.
 intros State Utf8 Size Vector Prefix Pointers CountBound Index Owned Run.
 set(Inv:=fun m=>TenSourceState names levels lists graph persistent scratch m handles nameHandles levelHandles raw/\CtorVector m ctorBase records/\OrderPrefix m source pointers/\Z.of_nat(List.length(AguaL.bytes m 243))<wordModulus).
 assert(Framed:forall m after,WordStoreFrame[68]%nat m after->Inv m->Inv after).
 { intros m after Frame[Before[Records[Ordered Bytes]]];split.
   - eapply decl_source_state;try exact Before;try reflexivity;apply permanent_declaration_frame;exact Frame.
   - split;[eapply install_ctor_vector;[exact Frame|exact Records]|split].
     + eapply install_order_prefix;[exact Frame|exact Ordered].
     + rewrite(word_store_bytes _ _ _ Frame);exact Bytes. }
 assert(Element:forall k start input values after position,Inv(heap start)->ParamReady(heap start)->locals start 1=source->locals start 3=W(Z.of_nat position)->(position<List.length ordered)%nat->
   evalE installCtorAddress start=Ok input->invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram k)"ind_ctor"[input]start=Ok(values,after)->PermanentAppended(heap start)(heap after)).
 { intros k start input values after position[Before[Records[Ordered Bytes]]]Ready Source At Inside Input Call.
   destruct(nth_error ordered position)as[record|]eqn:Found;[|apply nth_error_None in Found;lia].
   destruct(ordered_record_at(heap start)source ctorBase records pointers ordered position record Records Ordered Pointers Found)as[RecordOwned Stored].
   cbn[installCtorAddress evalE evalBin bind]in Input;rewrite Source,At in Input.
   pose proof(front_id_ld64 _ _ _ _ Input)as Pointer;rewrite Pointer in Stored.
   destruct(checker_inductive_ctor_install_append names levels lists graph persistent scratch k start input record values after handles nameHandles levelHandles raw rich Ready Before Utf8 Bytes Stored Call)
   as(q&decoded&Returned&Locals&ResultOwned&After&Decoded&Meaning&Appended);exact Appended. }
 destruct(install_vector_frame AguaCheckerSourceProgram "inst_ctors" "ind_ctor" installCtorAddress checker_inst_ctors_lookup source(List.length ordered)Inv Framed Element fuel s destination index returned final CountBound Index ltac:(split;[exact State|split;[exact Vector|split;assumption]])Owned Run)
 as[Returned[Locals[[After[Records[Ordered Bytes]]]Frame]]].
 split;[exact Returned|split;[exact Locals|split;[exact After|split;[exact Records|split;assumption]]]].
Qed.
Print Assumptions checker_inst_ctors_frame.
'''
def main():
 parser=argparse.ArgumentParser(description=__doc__);parser.add_argument('output',type=Path);args=parser.parse_args()
 source=ROOT/'con-agua-hol-light/artifact/staged/checker.prog'
 if hashlib.sha256(source.read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 _,functions=read_program(source)
 indices={key:next(i for i,f in enumerate(functions)if f[0]==name)for key,name in [('TYPES','inst_types'),('CTORS','inst_ctors'),('RECS','inst_recs'),('INSTALL','install_ind_d')]}
 text=TEXT.replace('@PARTS@',' '.join(f'AguaCheckerSourcePart{i:03d}'for i in sorted({n//32 for n in indices.values()})))
 for key,index in indices.items():text=text.replace('@'+key+'@',f'{index:04d}')
 args.output.mkdir(parents=True,exist_ok=True);(args.output/'AguaCheckerFrontInductiveInstallFrame.v').write_text(text)
 print('Generated original installation loop definitions and closed range frame endpoints.')
if __name__=='__main__':main()
