#!/usr/bin/env python3
"""Prove complete source maps and installed meanings for the three original loops."""
import argparse
from pathlib import Path
TEXT=r'''
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import Syntax ExportC X64Words X64CompilerBin AguaL AguaLArenaMemory ScanTypes AguaLWordStoreFrame AguaLFrontParamPutRoom AguaLFrontUtf8State
 AguaLFrontTenSourceState AguaLFrontDeclSourceState AguaLFrontInductivePermanentFrame AguaLFrontInductivePermanentOwnership AguaLFrontInductivePermanentAppend AguaLFrontInductivePermanentExtension
 AguaLFrontInductiveTypeVector AguaLFrontInductiveCtorVector AguaLFrontInductiveRecVector AguaLFrontInductiveRecLimits
 AguaLFrontInductiveOrderMemory AguaLFrontInductiveOrderResult AguaLFrontInductiveRecTraversalSource AguaLFrontIdGet
 AguaLFrontInductiveInstallCode AguaLFrontInductiveInstallCalls AguaLFrontInductiveInstallGuards AguaLFrontInductiveInstallInputs AguaLFrontInductiveInstallRange AguaLFrontInductiveInstallLoopFrame
 AguaCheckerSourceProgram AguaCheckerFrontInductiveTypeInstallAppend AguaCheckerFrontInductiveCtorInstallAppend AguaCheckerFrontInductiveRecInstallAppend AguaCheckerFrontInductiveInstallFrame AguaCheckerFrontInductiveInstallMeaning
 AguaLFrontInductiveInstallInfo AguaLFrontInductiveInstallInfoLower AguaLFrontInductiveInstallSource AguaLFrontInductiveInstallLoopSemantics AguaLFrontInductiveInstallMap.
Import ListNotations X64Words X64CompilerBin AguaL AguaLArenaMemory ScanTypes AguaLWordStoreFrame AguaLFrontParamPutRoom AguaLFrontUtf8State
 AguaLFrontTenSourceState AguaLFrontDeclSourceState AguaLFrontInductivePermanentFrame AguaLFrontInductivePermanentOwnership AguaLFrontInductivePermanentAppend AguaLFrontInductivePermanentExtension
 AguaLFrontInductiveTypeVector AguaLFrontInductiveCtorVector AguaLFrontInductiveRecVector AguaLFrontInductiveRecLimits
 AguaLFrontInductiveOrderMemory AguaLFrontInductiveOrderResult AguaLFrontInductiveRecTraversalSource AguaLFrontIdGet
 AguaLFrontInductiveInstallCode AguaLFrontInductiveInstallCalls AguaLFrontInductiveInstallGuards AguaLFrontInductiveInstallInputs AguaLFrontInductiveInstallRange AguaLFrontInductiveInstallLoopFrame
 AguaLFrontInductiveInstallInfo AguaLFrontInductiveInstallInfoLower AguaLFrontInductiveInstallSource AguaLFrontInductiveInstallLoopSemantics AguaLFrontInductiveInstallMap.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram exec invoke U W add.
Theorem checker_inst_types_installed names levels lists graph persistent scratch fuel s destination source records lower returned final handles nameHandles levelHandles raw rich:
 TenSourceState names levels lists graph persistent scratch(heap s)handles nameHandles levelHandles raw->Utf8State raw rich->
 Z.of_nat(List.length(AguaL.bytes(heap s)243))<wordModulus->TypeVector(heap s)source records->
 Z.of_nat(List.length records)<wordModulus->PermanentOwned(heap s)destination(W(Z.of_nat(List.length records)))->
 U destination+U(W(Z.of_nat(List.length records)))<=lower<=U(readWord(heap s)(tier0 68)(W 0))+1->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"inst_types"[destination;source;W(Z.of_nat(List.length records));W 0]s=Ok(returned,final)->
 returned=[W 0]/\locals final=locals s/\TenSourceState names levels lists graph persistent scratch(heap final)handles nameHandles levelHandles raw/\
 TypeVector(heap final)source records/\InstallRangeFrame(heap s)(heap final)destination(W(Z.of_nat(List.length records)))0/\
 exists infos,ExportC.mapM(typeInfoOf(ExportC.stateLk rich))records=inr infos/\List.length infos=List.length records/\
 PermanentInfoVector levels(heap final)lower destination infos.
Proof.
 intros State Utf8 Size Vector CountBound Owned Lower Run.
 set(Inv:=fun m=>TenSourceState names levels lists graph persistent scratch m handles nameHandles levelHandles raw/\TypeVector m source records/\Z.of_nat(List.length(AguaL.bytes m 243))<wordModulus).
 assert(Framed:forall m after,WordStoreFrame[68]%nat m after->Inv m->Inv after).
 { intros m after Frame[Before[Records Bytes]];split.
   - eapply decl_source_state;try exact Before;try reflexivity;apply permanent_declaration_frame;exact Frame.
   - split;[eapply install_type_vector;[exact Frame|exact Records]|rewrite(word_store_bytes _ _ _ Frame);exact Bytes]. }
 set(ResultAt:=fun position info=>exists record,nth_error records position=Some record/\typeInfoOf(ExportC.stateLk rich)record=inr info).
 assert(MeaningFrame:forall m after base size boundary q info,Inv m->Inv after->PermanentExtension m after base size->U base+U size<=boundary->
   PermanentIndInfo levels m boundary q info->PermanentIndInfo levels after boundary q info).
 { intros m after base size boundary q info Before After Extension End Meaning;exact(permanent_info_extended_lower names levels lists graph persistent scratch m after handles nameHandles levelHandles raw base size boundary q info(proj1 Before)(proj1 After)Extension End Meaning). }
 assert(Element:forall k start input values after position boundary,Inv(heap start)->ParamReady(heap start)->locals start 1=source->locals start 3=W(Z.of_nat position)->(position<List.length records)%nat->
   boundary<=U(readWord(heap start)(tier0 68)(W 0))+1->
   evalE installRecordAddress start=Ok input->invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram k)"ind_type"[input]start=Ok(values,after)->
   exists q info,values=[q]/\ResultAt position info/\PermanentIndInfo levels(heap after)boundary q info/\PermanentAppended(heap start)(heap after)).
 { intros k start input values after position boundary[Before[Records Bytes]]Ready Source At Inside Bound Input Call.
   destruct(nth_error records position)as[record|]eqn:Found;[|apply nth_error_None in Found;lia].
   destruct(Records position record Found)as[RecordOwned Stored].
   cbn[installRecordAddress evalE evalBin bind]in Input;rewrite Source,At,type_address_word in Input;injection Input as Pointer;subst input.
   destruct(checker_inductive_type_installed_meaning names levels lists graph persistent scratch k start(typeAddress source position)record boundary values after handles nameHandles levelHandles raw rich Ready Before Utf8 Bytes Stored Bound Call)
   as(q&info&Returned&Locals&Fresh&After&Decoded&Meaning&Appended).
   exists q,info;split;[exact Returned|split;[exists record;split;assumption|split;assumption]]. }
 destruct(install_vector_semantics AguaCheckerSourceProgram "inst_types" "ind_type" installRecordAddress checker_inst_types_lookup source(List.length records)Inv Framed ConstantInfo ResultAt(PermanentIndInfo levels)MeaningFrame Element fuel s destination lower 0 returned final CountBound ltac:(lia) ltac:(split;[exact State|split;assumption])Owned Lower Run)
 as[Returned[Locals[[After[Records Bytes]][Frame Suffix]]]].
 split;[exact Returned|split;[exact Locals|split;[exact After|split;[exact Records|split;[exact Frame|]]]]].
 apply installed_source_vector;intros position Inside;exact(Suffix position ltac:(lia)).
Qed.

Print Assumptions checker_inst_types_installed.
Theorem checker_inst_recs_installed names levels lists graph persistent scratch fuel s destination source records lower returned final handles nameHandles levelHandles raw rich:
 TenSourceState names levels lists graph persistent scratch(heap s)handles nameHandles levelHandles raw->Utf8State raw rich->
 Z.of_nat(List.length(AguaL.bytes(heap s)243))<wordModulus->RecVector(heap s)source records->Forall RecLimits records->
 Z.of_nat(List.length records)<wordModulus->PermanentOwned(heap s)destination(W(Z.of_nat(List.length records)))->
 U destination+U(W(Z.of_nat(List.length records)))<=lower<=U(readWord(heap s)(tier0 68)(W 0))+1->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"inst_recs"[destination;source;W(Z.of_nat(List.length records));W 0]s=Ok(returned,final)->
 returned=[W 0]/\locals final=locals s/\TenSourceState names levels lists graph persistent scratch(heap final)handles nameHandles levelHandles raw/\
 RecVector(heap final)source records/\InstallRangeFrame(heap s)(heap final)destination(W(Z.of_nat(List.length records)))0/\
 exists infos,ExportC.mapM(recInfoOf(ExportC.stateLk rich))records=inr infos/\List.length infos=List.length records/\
 PermanentInfoVector levels(heap final)lower destination infos.
Proof.
 intros State Utf8 Size Vector Limits CountBound Owned Lower Run.
 set(Inv:=fun m=>TenSourceState names levels lists graph persistent scratch m handles nameHandles levelHandles raw/\RecVector m source records/\Z.of_nat(List.length(AguaL.bytes m 243))<wordModulus).
 assert(Framed:forall m after,WordStoreFrame[68]%nat m after->Inv m->Inv after).
 { intros m after Frame[Before[Records Bytes]];split.
   - eapply decl_source_state;try exact Before;try reflexivity;apply permanent_declaration_frame;exact Frame.
   - split;[eapply install_rec_vector;[exact Frame|exact Records]|rewrite(word_store_bytes _ _ _ Frame);exact Bytes]. }
 set(ResultAt:=fun position info=>exists record,nth_error records position=Some record/\recInfoOf(ExportC.stateLk rich)record=inr info).
 assert(MeaningFrame:forall m after base size boundary q info,Inv m->Inv after->PermanentExtension m after base size->U base+U size<=boundary->
   PermanentIndInfo levels m boundary q info->PermanentIndInfo levels after boundary q info).
 { intros m after base size boundary q info Before After Extension End Meaning;exact(permanent_info_extended_lower names levels lists graph persistent scratch m after handles nameHandles levelHandles raw base size boundary q info(proj1 Before)(proj1 After)Extension End Meaning). }
 assert(Element:forall k start input values after position boundary,Inv(heap start)->ParamReady(heap start)->locals start 1=source->locals start 3=W(Z.of_nat position)->(position<List.length records)%nat->
   boundary<=U(readWord(heap start)(tier0 68)(W 0))+1->
   evalE installRecordAddress start=Ok input->invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram k)"ind_rec"[input]start=Ok(values,after)->
   exists q info,values=[q]/\ResultAt position info/\PermanentIndInfo levels(heap after)boundary q info/\PermanentAppended(heap start)(heap after)).
 { intros k start input values after position boundary[Before[Records Bytes]]Ready Source At Inside Bound Input Call.
   destruct(nth_error records position)as[record|]eqn:Found;[|apply nth_error_None in Found;lia].
   destruct(Records position record Found)as[RecordOwned Stored].
   cbn[installRecordAddress evalE evalBin bind]in Input;rewrite Source,At,rec_address_word in Input;injection Input as Pointer;subst input.
   assert(RecordLimits:RecLimits record).
   { rewrite Forall_forall in Limits;apply Limits;eapply nth_error_In;exact Found. }
   destruct(checker_inductive_rec_installed_meaning names levels lists graph persistent scratch k start(recAddress source position)record boundary values after handles nameHandles levelHandles raw rich Ready Before Utf8 Bytes Stored RecordLimits Bound Call)
   as(q&info&Returned&Locals&Fresh&After&Decoded&Meaning&Appended).
   exists q,info;split;[exact Returned|split;[exists record;split;assumption|split;assumption]]. }
 destruct(install_vector_semantics AguaCheckerSourceProgram "inst_recs" "ind_rec" installRecordAddress checker_inst_recs_lookup source(List.length records)Inv Framed ConstantInfo ResultAt(PermanentIndInfo levels)MeaningFrame Element fuel s destination lower 0 returned final CountBound ltac:(lia) ltac:(split;[exact State|split;assumption])Owned Lower Run)
 as[Returned[Locals[[After[Records Bytes]][Frame Suffix]]]].
 split;[exact Returned|split;[exact Locals|split;[exact After|split;[exact Records|split;[exact Frame|]]]]].
 apply installed_source_vector;intros position Inside;exact(Suffix position ltac:(lia)).
Qed.

Print Assumptions checker_inst_recs_installed.
Theorem checker_inst_ctors_installed names levels lists graph persistent scratch fuel s destination source ctorBase records pointers ordered lower returned final handles nameHandles levelHandles raw rich:
 TenSourceState names levels lists graph persistent scratch(heap s)handles nameHandles levelHandles raw->Utf8State raw rich->
 Z.of_nat(List.length(AguaL.bytes(heap s)243))<wordModulus->CtorVector(heap s)ctorBase records->OrderPrefix(heap s)source pointers->
 Forall2(CtorPointer ctorBase records)pointers ordered->
 Z.of_nat(List.length ordered)<wordModulus->PermanentOwned(heap s)destination(W(Z.of_nat(List.length ordered)))->
 U destination+U(W(Z.of_nat(List.length ordered)))<=lower<=U(readWord(heap s)(tier0 68)(W 0))+1->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"inst_ctors"[destination;source;W(Z.of_nat(List.length ordered));W 0]s=Ok(returned,final)->
 returned=[W 0]/\locals final=locals s/\TenSourceState names levels lists graph persistent scratch(heap final)handles nameHandles levelHandles raw/\
 CtorVector(heap final)ctorBase records/\OrderPrefix(heap final)source pointers/\InstallRangeFrame(heap s)(heap final)destination(W(Z.of_nat(List.length ordered)))0/\
 exists infos,ExportC.mapM(ctorInfoOf(ExportC.stateLk rich))ordered=inr infos/\List.length infos=List.length ordered/\
 PermanentInfoVector levels(heap final)lower destination infos.
Proof.
 intros State Utf8 Size Vector Prefix Pointers CountBound Owned Lower Run.
 set(Inv:=fun m=>TenSourceState names levels lists graph persistent scratch m handles nameHandles levelHandles raw/\CtorVector m ctorBase records/\OrderPrefix m source pointers/\Z.of_nat(List.length(AguaL.bytes m 243))<wordModulus).
 assert(Framed:forall m after,WordStoreFrame[68]%nat m after->Inv m->Inv after).
 { intros m after Frame[Before[Records[Ordered Bytes]]];split.
   - eapply decl_source_state;try exact Before;try reflexivity;apply permanent_declaration_frame;exact Frame.
   - split;[eapply install_ctor_vector;[exact Frame|exact Records]|split].
     + eapply install_order_prefix;[exact Frame|exact Ordered].
     + rewrite(word_store_bytes _ _ _ Frame);exact Bytes. }
 set(ResultAt:=fun position info=>exists record,nth_error ordered position=Some record/\ctorInfoOf(ExportC.stateLk rich)record=inr info).
 assert(MeaningFrame:forall m after base size boundary q info,Inv m->Inv after->PermanentExtension m after base size->U base+U size<=boundary->
   PermanentIndInfo levels m boundary q info->PermanentIndInfo levels after boundary q info).
 { intros m after base size boundary q info Before After Extension End Meaning;exact(permanent_info_extended_lower names levels lists graph persistent scratch m after handles nameHandles levelHandles raw base size boundary q info(proj1 Before)(proj1 After)Extension End Meaning). }
 assert(Element:forall k start input values after position boundary,Inv(heap start)->ParamReady(heap start)->locals start 1=source->locals start 3=W(Z.of_nat position)->(position<List.length ordered)%nat->
   boundary<=U(readWord(heap start)(tier0 68)(W 0))+1->
   evalE installCtorAddress start=Ok input->invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram k)"ind_ctor"[input]start=Ok(values,after)->
   exists q info,values=[q]/\ResultAt position info/\PermanentIndInfo levels(heap after)boundary q info/\PermanentAppended(heap start)(heap after)).
 { intros k start input values after position boundary[Before[Records[Ordered Bytes]]]Ready Source At Inside Bound Input Call.
   destruct(nth_error ordered position)as[record|]eqn:Found;[|apply nth_error_None in Found;lia].
   destruct(ordered_record_at(heap start)source ctorBase records pointers ordered position record Records Ordered Pointers Found)as[RecordOwned Stored].
   cbn[installCtorAddress evalE evalBin bind]in Input;rewrite Source,At in Input.
   pose proof(front_id_ld64 _ _ _ _ Input)as Pointer;rewrite Pointer in Stored.
   destruct(checker_inductive_ctor_installed_meaning names levels lists graph persistent scratch k start input record boundary values after handles nameHandles levelHandles raw rich Ready Before Utf8 Bytes Stored Bound Call)
   as(q&info&Returned&Locals&Fresh&After&Decoded&Meaning&Appended).
   exists q,info;split;[exact Returned|split;[exists record;split;assumption|split;assumption]]. }
 destruct(install_vector_semantics AguaCheckerSourceProgram "inst_ctors" "ind_ctor" installCtorAddress checker_inst_ctors_lookup source(List.length ordered)Inv Framed ConstantInfo ResultAt(PermanentIndInfo levels)MeaningFrame Element fuel s destination lower 0 returned final CountBound ltac:(lia) ltac:(split;[exact State|split;[exact Vector|split;assumption]])Owned Lower Run)
 as[Returned[Locals[[After[Records[Ordered Bytes]]][Frame Suffix]]]].
 split;[exact Returned|split;[exact Locals|split;[exact After|split;[exact Records|split;[exact Ordered|split;[exact Frame|]]]]]].
 apply installed_source_vector;intros position Inside;exact(Suffix position ltac:(lia)).
Qed.

Print Assumptions checker_inst_ctors_installed.
'''
def main():
 parser=argparse.ArgumentParser(description=__doc__);parser.add_argument('output',type=Path);args=parser.parse_args()
 args.output.mkdir(parents=True,exist_ok=True);(args.output/'AguaCheckerFrontInductiveInstallSemantics.v').write_text(TEXT)
 print('Generated exact original installation loop source maps and permanent physical meanings.')
if __name__=='__main__':main()
