#!/usr/bin/env python3
"""Refine original ind_rec to its complete permanent rich source record."""
import argparse,hashlib
from pathlib import Path
from embed_checker import read_program
from grow_clear_checker import ROOT,SOURCE_SHA
TEXT=r'''
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import Frontend Syntax ScanTypes ExportC X64Words AguaL AguaLArenaMemory AguaLWordStoreFrame AguaLFrontIdGet
 AguaLFrontTenSourceState AguaLFrontUtf8State AguaLFrontSourcePayloadNatural AguaLFrontSourceConstantPayload
 AguaLFrontParamPutRoom AguaLFrontParamPutFrame AguaLFrontParamPutPrefix AguaLFrontParamSlice AguaLFrontParamArrayFrame
 AguaLFrontDeclSourceState AguaLFrontInductiveWorkBlock AguaLFrontInductiveRecStored AguaLFrontInductiveRecLimits
 AguaLFrontInductivePermanentOwnership AguaLFrontInductivePermanentWords AguaLFrontInductivePermanentGeometry
 AguaLFrontInductivePermanentFrame AguaLFrontInductivePermanentExtension AguaLFrontInductivePermanentAppend AguaLFrontInductiveCvInputs
 AguaLFrontInductiveCvMeaning AguaLFrontInductiveRecMeaning AguaLFrontInductiveRecTail AguaLFrontInductiveAllocCode
 AguaLFrontInductiveRecPermanentInputs AguaLFrontInductiveRecInstallCode AguaLFrontInductiveRecInstallCalls AguaLFrontInductiveRecInstallStores
 AguaLFrontInductivePermanentRuleVector AguaLFrontInductivePermanentRuleExtension AguaLFrontInductiveRulesVectorGeometry
 AguaCheckerSourceProgram @PARTS@ AguaCheckerFrontInductiveAllocator AguaCheckerFrontInductiveCvSource
 AguaCheckerFrontInductiveCvStorage AguaCheckerFrontInductiveRulesInstall.
Import ListNotations ScanTypes X64Words AguaL AguaLArenaMemory AguaLWordStoreFrame AguaLFrontIdGet
 AguaLFrontTenSourceState AguaLFrontUtf8State AguaLFrontSourcePayloadNatural AguaLFrontSourceConstantPayload
 AguaLFrontParamPutRoom AguaLFrontParamPutFrame AguaLFrontParamPutPrefix AguaLFrontParamSlice AguaLFrontParamArrayFrame
 AguaLFrontDeclSourceState AguaLFrontInductiveWorkBlock AguaLFrontInductiveRecStored AguaLFrontInductiveRecLimits
 AguaLFrontInductivePermanentOwnership AguaLFrontInductivePermanentWords AguaLFrontInductivePermanentGeometry
 AguaLFrontInductivePermanentFrame AguaLFrontInductivePermanentExtension AguaLFrontInductivePermanentAppend AguaLFrontInductiveCvInputs
 AguaLFrontInductiveCvMeaning AguaLFrontInductiveRecMeaning AguaLFrontInductiveRecTail AguaLFrontInductiveAllocCode
 AguaLFrontInductiveRecPermanentInputs AguaLFrontInductiveRecInstallCode AguaLFrontInductiveRecInstallCalls AguaLFrontInductiveRecInstallStores
 AguaLFrontInductivePermanentRuleVector AguaLFrontInductivePermanentRuleExtension AguaLFrontInductiveRulesVectorGeometry.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Theorem checker_inductive_rec_append_definition:AguaCheckerSourceFn@REC@=exactIndRec.
Proof. vm_compute;reflexivity. Qed.
Theorem checker_inductive_rec_append_lookup:lookup AguaCheckerSourceProgram "ind_rec"=Some exactIndRec.
Proof. rewrite <-checker_inductive_rec_append_definition;vm_compute;reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram exec U W add mul set64.
Theorem checker_inductive_rec_install_append names levels lists graph persistent scratch fuel s t record returned final handles nameHandles levelHandles raw rich:
 ParamReady(heap s)->TenSourceState names levels lists graph persistent scratch(heap s)handles nameHandles levelHandles raw->Utf8State raw rich->
 Z.of_nat(List.length(AguaL.bytes(heap s)243))<wordModulus->RecStored(heap s)t record->RecLimits record->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"ind_rec"[t]s=Ok(returned,final)->
 exists q cv rules,returned=[q]/\locals final=locals s/\PermanentOwned(heap final)q(W 9)/\
 TenSourceState names levels lists graph persistent scratch(heap final)handles nameHandles levelHandles raw/\
 ExportC.mapM(ExportC.ruleOf(ExportC.stateLk rich))(recRules record)=inr rules/\
 ExportC.cvOf(ExportC.stateLk rich)(recCV record)=inr cv/\
 PermanentRecMeaning levels(heap final)q cv
 (recNumParams record+recNumMotives record+recNumMinors record+recNumIndices record)
 (recNumParams record+recNumMotives record+recNumMinors record)rules/\PermanentAppended(heap s)(heap final).
Proof.
 intros Ready State Utf8 Size Stored Limits Run.
 destruct fuel as[|fuel];[unfold invoke in Run;rewrite checker_inductive_rec_append_lookup in Run;discriminate|].
 unfold invoke in Run;rewrite checker_inductive_rec_append_lookup in Run.
 change((r<-step AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)indRecBody(AguaL.State(heap s)(localsInit[t]));;
 let '(signal,after):=r in Ok(retVal signal,AguaL.State(heap after)(locals s)))=Ok(returned,final))in Run.
 destruct(step AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)indRecBody(AguaL.State(heap s)(localsInit[t])))as[[signal last]|error]eqn:Body;cbn[bind]in Run;[|discriminate].
 injection Run as Returned Final.
 destruct(ind_rec_body_calls _ _ _ _ _ Body)
 as(allocationValues&allocated&pointer&count&ruleValues&ruled&n&ps&ty&cvValues&installed&Allocate&TagBound&PointerRead&CountRead&RulesCall&NameRead&ParamsRead&TypeRead&Cv&Tail).
 destruct fuel as[|fuel];[unfold invoke in Allocate;rewrite checker_inductive_alloc_lookup in Allocate;discriminate|].
 destruct(checker_inductive_alloc_ready(Datatypes.S fuel)(AguaL.State(heap s)(localsInit[t]))(W 9)allocationValues allocated Ready Allocate)
 as[AllocatedLocals[q[AllocatedValues[Base[Header[AllocatedReady[Written[Arrays Prefix]]]]]]]].
 subst allocationValues;set(tagged:=indRecTagged allocated[q])in *.
 assert(TagHeap:heap tagged=set64(heap allocated)(tier0 68)q(W 5))by reflexivity.
 assert(TagSource:locals tagged 0=t).
 { unfold tagged,indRecTagged;cbn[setHeap setLocs setLoc heap locals Nat.eqb];rewrite AllocatedLocals;reflexivity. }
 assert(TagBase:locals tagged 1=q)by reflexivity.
 assert(AllocatedOwned:PermanentOwned(heap allocated)q(W 9)).
 { eapply permanent_allocated;[exact AllocatedReady|exact Base|exact Header]. }
 destruct(permanent_field_preserved _ q(W 9)(W 0)(W 5)AllocatedOwned ltac:(change(0<9);lia))as[TagPreserved[TagValue Others]].
 rewrite add_zero in TagPreserved,TagValue,Others;rewrite <-TagHeap in TagPreserved,TagValue,Others.
 pose proof(permanent_preserved_owned _ _ _ _ TagPreserved)as TaggedOwned.
 assert(InitialFrame:WordStoreFrame[68]%nat(heap s)(heap tagged)).
 { eapply word_store_trans;[exact(permanent_parameter_frame _ _ Written Arrays)|exact(permanent_preserved_frame _ _ _ _ TagPreserved)]. }
 assert(TaggedState:TenSourceState names levels lists graph persistent scratch(heap tagged)handles nameHandles levelHandles raw).
 { eapply decl_source_state;try exact State;try reflexivity;apply permanent_declaration_frame;exact InitialFrame. }
 pose proof(rec_permanent_frame _ _ t record InitialFrame Stored)as TaggedStored.
 destruct(rec_permanent_rules_input _ _ _ TaggedStored Limits)as[RawVector RawCount].
 rewrite TagSource in PointerRead,CountRead.
 pose proof(front_id_ld64 _ _ _ _ PointerRead)as PointerWord;pose proof(front_id_ld64 _ _ _ _ CountRead)as CountWord.
 rewrite PointerWord in RawVector;rewrite CountWord in RawCount.
 destruct(checker_inductive_rules_install names levels lists graph persistent scratch(Datatypes.S fuel)tagged pointer count(recRules record)handles nameHandles levelHandles raw rich ruleValues ruled
 (proj1 TaggedOwned)TaggedState Utf8 RawVector RawCount RulesCall)
 as(lo&rules&RuleValues&RulesLocals&CountBound&RulesBase&RulesHeader&RulesExtension&RulesPrefix&RuledState&RichRules&RulesLength&RulesMeaning).
 subst ruleValues.
 assert(RuledOwned:PermanentOwned(heap ruled)q(W 9)).
 { eapply permanent_owned_growth;[exact TaggedOwned|exact(proj1(permanent_extended_owned _ _ _ _ RulesExtension))|exact(permanent_extended_growth _ _ _ _ RulesExtension)]. }
 assert(RulesAfter:U q+9<=U lo).
 { rewrite RulesBase,(permanent_preserved_header _ _ _ _ TagPreserved);cbn[heap]in Base,Header;change(U(W 9))with 9 in Header;rewrite Header,Base;lia. }
 assert(RuledTag:readWord(heap ruled)(tier0 68)q=W 5).
 { rewrite RulesPrefix;[exact TagValue|destruct TaggedOwned as[_[Positive Span]];change(U(W 9))with 9 in Span;lia]. }
 pose proof(rec_permanent_frame _ _ t record(permanent_extended_frame _ _ _ _ RulesExtension)TaggedStored)as RuledStored.
 set(cvReady:=setLocs ruled[3%nat;4%nat][lo;count])in *.
 assert(CvHeap:heap cvReady=heap ruled)by reflexivity.
 assert(CvSource:locals cvReady 0=t).
 { unfold cvReady;cbn[setLocs setLoc hd tl locals Nat.eqb];rewrite RulesLocals;exact TagSource. }
 assert(CvBase:locals cvReady 1=q).
 { unfold cvReady;cbn[setLocs setLoc hd tl locals Nat.eqb];rewrite RulesLocals;exact TagBase. }
 assert(CvRuleBase:locals cvReady 3=lo)by reflexivity.
 assert(CvRuleCount:locals cvReady 4=count)by reflexivity.
 rewrite CvSource in NameRead,ParamsRead,TypeRead;rewrite CvBase in Cv.
 pose proof(front_id_ld64 _ _ _ _ NameRead)as NameWord;pose proof(front_id_ld64 _ _ _ _ ParamsRead)as ParamsWord;pose proof(front_id_ld64 _ _ _ _ TypeRead)as TypeWord.
 destruct(rec_cv_inputs _ _ _ RuledStored)as[Name[Pointer Ty]].
 change(heap ruled)with(heap cvReady)in Name,Pointer,Ty.
 rewrite NameWord in Name;rewrite ParamsWord in Pointer;rewrite TypeWord in Ty.
 assert(CvOwned:PermanentOwned(heap cvReady)(add q(W 1))(W 4)).
 { rewrite CvHeap;apply permanent_subblock with(base:=q)(size:=W 9);[exact RuledOwned|change(1<9);lia|change(1+4<=9);lia]. }
 assert(CvSize:Z.of_nat(List.length(AguaL.bytes(heap cvReady)243))<wordModulus).
 { rewrite CvHeap,(word_store_bytes _ _ _(permanent_extended_frame _ _ _ _ RulesExtension)),(word_store_bytes _ _ _ InitialFrame);exact Size. }
 destruct(checker_inductive_cv_source names levels lists graph persistent scratch fuel cvReady(add q(W 1))n ps ty(recCV record)cvValues installed
 handles nameHandles levelHandles raw rich CvOwned RuledState Utf8 CvSize Name Ty Pointer Cv)
 as[CvValues[CvLocals[CvDestination[InstalledState[decoded[RichCv CvMeaning]]]]]].
 destruct(checker_inductive_cv_storage fuel cvReady(add q(W 1))n ps ty cvValues installed CvOwned Cv)
 as(_&_&Extended&nh&th&pool&params&loaded&Pool&InstalledHeader&InstalledMemory&Slice&LoadedReady&CvPreserved).
 assert(InstalledOwned:PermanentOwned(heap installed)q(W 9)).
 { eapply permanent_owned_growth;[exact RuledOwned|exact(proj1(permanent_extended_owned _ _ _ _ Extended))|exact(permanent_extended_growth _ _ _ _ Extended)]. }
 assert(One:U(add q(W 1))=U q+1).
 { exact(proj1(work_block_address _ 68 q(W 9)(W 1)(proj1 RuledOwned)(proj2 RuledOwned)ltac:(change(1<9);lia))). }
 assert(InstalledTag:readWord(heap installed)(tier0 68)q=W 5).
 { rewrite(permanent_extended_prefix _ _ _ _ Extended q);[exact RuledTag|change(0<U q<=U(readWord(heap ruled)(tier0 68)(W 0)));destruct RuledOwned as[_[Positive Span]];change(U(W 9))with 9 in Span;lia|left;rewrite One;lia]. }
 assert(PoolAfter:U q+9<=U pool+1).
 { rewrite Pool;change(heap cvReady)with(heap ruled);destruct RuledOwned as[_[Positive Span]];change(U(W 9))with 9 in Span;lia. }
 assert(LoadedOwned:PermanentOwned(heap loaded)(add q(W 1))(W 4)).
 { eapply permanent_owned_growth;[exact CvOwned|exact LoadedReady|rewrite <-(permanent_preserved_header _ _ _ _ CvPreserved),InstalledHeader,Pool;pose proof(U_range params);lia]. }
 assert(InstalledPointer:readWord(heap installed)(tier0 68)(add(add q(W 1))(W 1))=add pool(W 1)).
 { rewrite InstalledMemory;cbn[heap];exact(permanent_words_value [nh;add pool(W 1);params;th](heap loaded)(add q(W 1))(W 4)0 1 _ LoadedOwned ltac:(change(0+4<=4);lia)eq_refl). }
 assert(RuleCount:U count=Z.of_nat(List.length rules))by(rewrite RulesLength;exact RawCount).
 assert(RuleAddresses:forall index,(index<List.length rules)%nat->U q+9<=U(permanentRuleAddress lo index)).
 { intros index Bound;rewrite(rule_vector_address_unsigned(heap ruled)lo count index CountBound(permanent_extended_owned _ _ _ _ RulesExtension)ltac:(rewrite RuleCount;lia));lia. }
 assert(InstalledRules:PermanentRuleVector levels(heap installed)lo rules).
 { eapply permanent_rule_vector_extended;[exact RuledState|exact InstalledState|exact RulesMeaning|exact Extended|].
   intros index Bound;right;rewrite One;change(U(W 4))with 4;specialize(RuleAddresses index Bound);lia. }
 pose proof(rec_permanent_frame _ _ t record(permanent_extended_frame _ _ _ _ Extended)RuledStored)as InstalledStored.
 destruct(rec_permanent_positions _ _ _ InstalledStored Limits)as[Minor Major].
 subst cvValues;destruct(ind_rec_stores _ _ _ _ _ Tail)as[Signal[TailMemory TailLocals]].
 cbn[heap locals setLocs setLoc hd tl Nat.eqb]in Signal,TailMemory.
 rewrite CvLocals,CvSource,CvBase,CvRuleBase,CvRuleCount in TailMemory.
 rewrite CvLocals,CvBase in Signal.
 destruct(permanent_rec_tail names levels lists graph persistent scratch(heap installed)(heap last)handles nameHandles levelHandles raw q t decoded
 (recNumParams record+recNumMotives record+recNumMinors record+recNumIndices record)
 (recNumParams record+recNumMotives record+recNumMinors record)pool params lo count rules
 InstalledOwned InstalledState InstalledTag CvMeaning InstalledPointer Slice PoolAfter Major Minor RuleCount InstalledRules RuleAddresses TailMemory)
 as[FinalOwned[FinalState Meaning]].
 assert(AllocatedAppend:PermanentAppended(heap s)(heap allocated)).
 { constructor;[exact AllocatedReady|cbn[heap]in Header;rewrite Header;pose proof(U_range(W 9));lia|
 exact(permanent_parameter_frame _ _ Written Arrays)|exact Prefix]. }
 assert(TaggedAppend:PermanentAppended(heap s)(heap tagged)).
 { eapply permanent_appended_preserved;[exact AllocatedAppend|exact TagPreserved|cbn[heap]in Base;lia]. }
 assert(RuledAppend:PermanentAppended(heap s)(heap ruled)).
 { eapply permanent_appended_trans;[exact TaggedAppend|].
   constructor;[exact(proj1(permanent_extended_owned _ _ _ _ RulesExtension))|
   exact(permanent_extended_growth _ _ _ _ RulesExtension)|exact(permanent_extended_frame _ _ _ _ RulesExtension)|exact RulesPrefix]. }
 assert(InstalledAppend:PermanentAppended(heap s)(heap installed)).
 { eapply permanent_appended_extended;[exact RuledAppend|exact Extended|rewrite One;cbn[heap]in Base;lia]. }
 assert(LastPreserved:PermanentPreserved(heap installed)(heap last)q(W 9)).
 { rewrite TailMemory;apply permanent_words_preserved;[exact InstalledOwned|change(5+4<=9);lia]. }
 assert(LastAppend:PermanentAppended(heap s)(heap last)).
 { eapply permanent_appended_preserved;[exact InstalledAppend|exact LastPreserved|cbn[heap]in Base;lia]. }
 rewrite Signal in Returned;cbn[retVal]in Returned;subst returned final;cbn[heap].
 exists q,decoded,rules;split;[reflexivity|split;[reflexivity|split;[exact FinalOwned|split;[exact FinalState|split;[exact RichRules|split;[exact RichCv|split;[exact Meaning|exact LastAppend]]]]]]].
Qed.
Print Assumptions checker_inductive_rec_install_append.
'''
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 source=ROOT/'con-agua-hol-light/artifact/staged/checker.prog'
 if hashlib.sha256(source.read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 _,functions=read_program(source);index=next(i for i,f in enumerate(functions)if f[0]=='ind_rec')
 text=TEXT.replace('@PARTS@',f'AguaCheckerSourcePart{index//32:03d}').replace('@REC@',f'{index:04d}')
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerFrontInductiveRecInstallAppend.v').write_text(text)
 print('Generated full original ind_rec and complete old permanent-prefix preservation.')
if __name__=='__main__':main()
