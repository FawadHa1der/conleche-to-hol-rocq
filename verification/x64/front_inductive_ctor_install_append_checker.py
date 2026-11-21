#!/usr/bin/env python3
"""Refine original ind_ctor while deriving complete old-prefix preservation."""
import argparse,hashlib
from pathlib import Path
from embed_checker import read_program
from grow_clear_checker import ROOT,SOURCE_SHA
TEXT=r'''
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import Frontend Syntax ScanTypes ExportC X64Words AguaL AguaLArenaMemory AguaLWordStoreFrame AguaLFrontIdGet
 AguaLFrontTenSourceState AguaLFrontUtf8State AguaLFrontSourcePayloadNatural AguaLFrontSourceConstantPayload
 AguaLFrontParamPutRoom AguaLFrontParamPutFrame AguaLFrontParamPutPrefix AguaLFrontParamSlice AguaLFrontParamArrayFrame
 AguaLFrontDeclSourceState AguaLFrontInductiveWorkBlock AguaLFrontInductiveCtorStored
 AguaLFrontInductivePermanentOwnership AguaLFrontInductivePermanentWords AguaLFrontInductivePermanentGeometry
 AguaLFrontInductivePermanentFrame AguaLFrontInductivePermanentExtension AguaLFrontInductivePermanentAppend AguaLFrontInductiveCvInputs
 AguaLFrontInductiveCvMeaning AguaLFrontInductiveCtorTail AguaLFrontInductiveCtorMeaning AguaLFrontInductiveCtorPermanentInputs AguaLFrontInductiveCtorInstallStores AguaLFrontInductiveAllocCode
 AguaLFrontInductiveCtorInstallCode AguaLFrontInductiveCtorInstallCalls
 AguaCheckerSourceProgram @PARTS@ AguaCheckerFrontInductiveAllocator AguaCheckerFrontInductivePermanentEntries
 AguaCheckerFrontInductiveCvSource AguaCheckerFrontInductiveCvStorage.
Import ListNotations ScanTypes X64Words AguaL AguaLArenaMemory AguaLWordStoreFrame AguaLFrontIdGet
 AguaLFrontTenSourceState AguaLFrontUtf8State AguaLFrontSourcePayloadNatural AguaLFrontSourceConstantPayload
 AguaLFrontParamPutRoom AguaLFrontParamPutFrame AguaLFrontParamPutPrefix AguaLFrontParamSlice AguaLFrontParamArrayFrame
 AguaLFrontDeclSourceState AguaLFrontInductiveWorkBlock AguaLFrontInductiveCtorStored
 AguaLFrontInductivePermanentOwnership AguaLFrontInductivePermanentWords AguaLFrontInductivePermanentGeometry
 AguaLFrontInductivePermanentFrame AguaLFrontInductivePermanentExtension AguaLFrontInductivePermanentAppend AguaLFrontInductiveCvInputs
 AguaLFrontInductiveCvMeaning AguaLFrontInductiveCtorTail AguaLFrontInductiveCtorMeaning AguaLFrontInductiveCtorPermanentInputs AguaLFrontInductiveCtorInstallStores AguaLFrontInductiveAllocCode
 AguaLFrontInductiveCtorInstallCode AguaLFrontInductiveCtorInstallCalls.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Theorem checker_inductive_ctor_append_definition:AguaCheckerSourceFn@TYPE@=exactIndCtor.
Proof. vm_compute;reflexivity. Qed.
Theorem checker_inductive_ctor_append_lookup:lookup AguaCheckerSourceProgram "ind_ctor"=Some exactIndCtor.
Proof. rewrite <-checker_inductive_ctor_append_definition;vm_compute;reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram exec U W add set64.
Theorem checker_inductive_ctor_install_append names levels lists graph persistent scratch fuel s t record returned final handles nameHandles levelHandles raw rich:
 ParamReady(heap s)->TenSourceState names levels lists graph persistent scratch(heap s)handles nameHandles levelHandles raw->Utf8State raw rich->
 Z.of_nat(List.length(AguaL.bytes(heap s)243))<wordModulus->CtorStored(heap s)t record->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"ind_ctor"[t]s=Ok(returned,final)->
 exists q decoded,returned=[q]/\locals final=locals s/\PermanentOwned(heap final)q(W 7)/\
 TenSourceState names levels lists graph persistent scratch(heap final)handles nameHandles levelHandles raw/\
 ExportC.cvOf(ExportC.stateLk rich)(ctorCV record)=inr decoded/\PermanentCtorMeaning levels(heap final)q decoded(ctorNumParams record)(ctorNumFields record)/\PermanentAppended(heap s)(heap final).
Proof.
 intros Ready State Utf8 Size Stored Run.
 destruct fuel as[|fuel];[unfold invoke in Run;rewrite checker_inductive_ctor_append_lookup in Run;discriminate|].
 unfold invoke in Run;rewrite checker_inductive_ctor_append_lookup in Run.
 change((r<-step AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)indCtorBody(AguaL.State(heap s)(localsInit[t]));;
 let '(signal,after):=r in Ok(retVal signal,AguaL.State(heap after)(locals s)))=Ok(returned,final))in Run.
 destruct(step AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)indCtorBody(AguaL.State(heap s)(localsInit[t])))as[[signal last]|error]eqn:Body;cbn[bind]in Run;[|discriminate].
 injection Run as Returned Final.
 destruct(ind_ctor_body_calls _ _ _ _ _ Body)
 as(allocationValues&allocated&n&ps&ty&cvValues&installed&Allocate&TagBound&NameRead&ParamsRead&CtorRead&Cv&Tail).
 destruct fuel as[|fuel];[unfold invoke in Allocate;rewrite checker_inductive_alloc_lookup in Allocate;discriminate|].
 destruct(checker_inductive_alloc_ready (Datatypes.S fuel)(AguaL.State(heap s)(localsInit[t]))(W 7)allocationValues allocated Ready Allocate)
 as[AllocatedLocals[q[AllocatedValues[Base[Header[AllocatedReady[Written[Arrays Prefix]]]]]]]].
 subst allocationValues.
 set(tagged:=indCtorTagged allocated[q])in *.
 assert(TagHeap:heap tagged=set64(heap allocated)(tier0 68)q(W 4))by reflexivity.
 assert(TagSource:locals tagged 0=t).
 { unfold tagged,indCtorTagged;cbn[setHeap setLocs setLoc heap locals Nat.eqb];rewrite AllocatedLocals;reflexivity. }
 assert(TagBase:locals tagged 1=q)by reflexivity.
 rewrite TagSource in NameRead,ParamsRead,CtorRead;rewrite TagBase in Cv.
 pose proof(front_id_ld64 _ _ _ _ NameRead)as NameWord.
 pose proof(front_id_ld64 _ _ _ _ ParamsRead)as ParamsWord.
 pose proof(front_id_ld64 _ _ _ _ CtorRead)as CtorWord.
 assert(AllocatedOwned:PermanentOwned(heap allocated)q(W 7)).
 { eapply permanent_allocated;[exact AllocatedReady|exact Base|exact Header]. }
 destruct(permanent_field_preserved _ q(W 7)(W 0)(W 4)AllocatedOwned ltac:(change(0<7);lia))as[TagPreserved[TagValue Others]].
 rewrite add_zero in TagPreserved,TagValue,Others;rewrite <-TagHeap in TagPreserved,TagValue,Others.
 pose proof(permanent_preserved_owned _ _ _ _ TagPreserved)as TaggedOwned.
 assert(InitialFrame:WordStoreFrame[68]%nat(heap s)(heap tagged)).
 { eapply word_store_trans;[exact(permanent_parameter_frame _ _ Written Arrays)|exact(permanent_preserved_frame _ _ _ _ TagPreserved)]. }
 assert(TaggedState:TenSourceState names levels lists graph persistent scratch(heap tagged)handles nameHandles levelHandles raw).
 { eapply decl_source_state;try exact State;try reflexivity;apply permanent_declaration_frame;exact InitialFrame. }
 assert(TaggedSize:Z.of_nat(List.length(AguaL.bytes(heap tagged)243))<wordModulus).
 { rewrite(word_store_bytes _ _ _ InitialFrame);exact Size. }
 pose proof(ctor_permanent_inputs_frame _ _ t record InitialFrame(ctor_permanent_inputs _ _ _ Stored))as TaggedInputs.
 destruct TaggedInputs as[[Name[Pointer Ty]][TaggedParams TaggedFields]].
 rewrite NameWord in Name;rewrite ParamsWord in Pointer;rewrite CtorWord in Ty.
 assert(CvOwned:PermanentOwned(heap tagged)(add q(W 1))(W 4)).
 { apply permanent_subblock with(base:=q)(size:=W 7);[exact TaggedOwned|change(1<7);lia|change(1+4<=7);lia]. }
 destruct(checker_inductive_cv_source names levels lists graph persistent scratch fuel tagged(add q(W 1))n ps ty(ctorCV record)cvValues installed
 handles nameHandles levelHandles raw rich CvOwned TaggedState Utf8 TaggedSize Name Ty Pointer Cv)
 as[CvValues[CvLocals[CvDestination[InstalledState[decoded[Rich CvMeaning]]]]]].
 destruct(checker_inductive_cv_storage fuel tagged(add q(W 1))n ps ty cvValues installed CvOwned Cv)
 as(_&_&Extended&nh&th&pool&count&loaded&Pool&InstalledHeader&InstalledMemory&Slice&LoadedReady&CvPreserved).
 assert(InstalledOwned:PermanentOwned(heap installed)q(W 7)).
 { eapply permanent_owned_growth;[exact TaggedOwned|exact(proj1(permanent_extended_owned _ _ _ _ Extended))|exact(permanent_extended_growth _ _ _ _ Extended)]. }
 assert(One:U(add q(W 1))=U q+1).
 { exact(proj1(work_block_address _ 68 q(W 7)(W 1)(proj1 TaggedOwned)(proj2 TaggedOwned)ltac:(change(1<7);lia))). }
 assert(InstalledTag:readWord(heap installed)(tier0 68)q=W 4).
 { rewrite(permanent_extended_prefix _ _ _ _ Extended q);[exact TagValue|destruct TaggedOwned as[_[Positive Span]];change(U(W 7))with 7 in Span;lia|left;rewrite One;lia]. }
 assert(PoolAfter:U q+7<=U pool+1).
 { rewrite Pool,(permanent_preserved_header _ _ _ _ TagPreserved);cbn[heap]in Base,Header;change(U(W 7))with 7 in Header;rewrite Header,Base;lia. }
 assert(LoadedOwned:PermanentOwned(heap loaded)(add q(W 1))(W 4)).
 { eapply permanent_owned_growth;[exact CvOwned|exact LoadedReady|].
   rewrite <-(permanent_preserved_header _ _ _ _ CvPreserved),InstalledHeader,Pool;pose proof(U_range count);lia. }
 assert(InstalledPointer:readWord(heap installed)(tier0 68)(add(add q(W 1))(W 1))=add pool(W 1)).
 { rewrite InstalledMemory;cbn[heap];exact(permanent_words_value [nh;add pool(W 1);count;th](heap loaded)(add q(W 1))(W 4)0 1 _ LoadedOwned ltac:(change(0+4<=4);lia)eq_refl). }
 assert(InstalledInputs:CtorPermanentInputs(heap installed)t record).
 { eapply ctor_permanent_inputs_frame;[exact(permanent_extended_frame _ _ _ _ Extended)|].
   eapply ctor_permanent_inputs_frame;[exact InitialFrame|exact(ctor_permanent_inputs _ _ _ Stored)]. }
 destruct InstalledInputs as[_[InstalledParams InstalledFields]].
 destruct(ind_ctor_stores _ _ _ _ _ Tail)as[Signal[Memory LastLocals]].
 subst cvValues;cbn[heap setLocs setLoc hd tl]in Memory.
 cbn[locals setLocs setLoc hd tl Nat.eqb]in Memory,Signal.
 rewrite CvLocals,TagBase,TagSource in Memory;rewrite CvLocals,TagBase in Signal.
 destruct(permanent_ctor_tail names levels lists graph persistent scratch _ _ handles nameHandles levelHandles raw q t decoded
 (ctorNumParams record)(ctorNumFields record)pool count InstalledOwned InstalledState InstalledTag CvMeaning InstalledPointer Slice PoolAfter
 InstalledParams InstalledFields Memory)as[FinalOwned[FinalState Meaning]].
 assert(AllocatedAppend:PermanentAppended(heap s)(heap allocated)).
 { constructor;[exact AllocatedReady|cbn[heap]in Header;rewrite Header;pose proof(U_range(W 7));lia|
 exact(permanent_parameter_frame _ _ Written Arrays)|exact Prefix]. }
 assert(TaggedAppend:PermanentAppended(heap s)(heap tagged)).
 { eapply permanent_appended_preserved;[exact AllocatedAppend|exact TagPreserved|cbn[heap]in Base;lia]. }
 assert(InstalledAppend:PermanentAppended(heap s)(heap installed)).
 { eapply permanent_appended_extended;[exact TaggedAppend|exact Extended|rewrite One;cbn[heap]in Base;lia]. }
 assert(LastPreserved:PermanentPreserved(heap installed)(heap last)q(W 7)).
 { rewrite Memory;apply permanent_words_preserved;[exact InstalledOwned|change(5+2<=7);lia]. }
 assert(LastAppend:PermanentAppended(heap s)(heap last)).
 { eapply permanent_appended_preserved;[exact InstalledAppend|exact LastPreserved|cbn[heap]in Base;lia]. }
 subst signal;cbn[retVal]in Returned;subst returned final;cbn[heap].
 exists q,decoded;split;[reflexivity|split;[reflexivity|split;[exact FinalOwned|split;[exact FinalState|split;[exact Rich|split;[exact Meaning|exact LastAppend]]]]]].
Qed.
Print Assumptions checker_inductive_ctor_install_append.
'''
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 source=ROOT/'con-agua-hol-light/artifact/staged/checker.prog'
 if hashlib.sha256(source.read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 _,functions=read_program(source);index=next(i for i,f in enumerate(functions)if f[0]=='ind_ctor')
 text=TEXT.replace('@PARTS@',f'AguaCheckerSourcePart{index//32:03d}').replace('@TYPE@',f'{index:04d}')
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerFrontInductiveCtorInstallAppend.v').write_text(text)
 print('Generated full original ind_ctor and old permanent-prefix preservation.')
if __name__=='__main__':main()
