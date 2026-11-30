#!/usr/bin/env python3
"""Derive actual recursor allocation, parameter and rule-vector separation."""
import argparse
from pathlib import Path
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
 AguaCheckerSourceProgram AguaCheckerFrontInductiveAllocator AguaCheckerFrontInductiveCvSource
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
From ConLeche Require Import AguaLFrontInductiveInstallAbove AguaLFrontInductiveInstallRecAbove AguaCheckerFrontInductiveCvAbove AguaCheckerFrontInductiveRecInstallAppend.
Import AguaLFrontInductiveInstallAbove AguaLFrontInductiveInstallRecAbove.
Local Opaque AguaCheckerSourceProgram exec U W add mul set64.
Theorem checker_inductive_rec_allocated_above names levels lists graph persistent scratch fuel s t record returned final handles nameHandles levelHandles raw rich:
 ParamReady(heap s)->TenSourceState names levels lists graph persistent scratch(heap s)handles nameHandles levelHandles raw->Utf8State raw rich->
 Z.of_nat(List.length(AguaL.bytes(heap s)243))<wordModulus->RecStored(heap s)t record->RecLimits record->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"ind_rec"[t]s=Ok(returned,final)->
 exists q,returned=[q]/\U q=U(readWord(heap s)(tier0 68)(W 0))+1/\PermanentRecAbove(heap final)q(U q).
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

 assert(Lower:U q<=U(readWord(heap cvReady)(tier0 68)(W 0))+1).
 { rewrite CvHeap;destruct RuledOwned as[Ready0[Positive Span]];change(U(W 9))with 9 in Span;lia. }
 destruct(checker_inductive_cv_allocated_above fuel cvReady(add q(W 1))n ps ty(U q)cvValues installed CvOwned Lower Cv)
 as[CvValues[CvLocals[Extension Above]]].
 assert(InstalledOwned:PermanentOwned(heap installed)q(W 9)).
 { eapply permanent_owned_growth;[exact RuledOwned|exact(proj1(permanent_extended_owned _ _ _ _ Extension))|exact(permanent_extended_growth _ _ _ _ Extension)]. }
 assert(InstalledRules:PermanentOwned(heap installed)lo(mul(W 11)count)).
 { eapply permanent_owned_growth;[exact(permanent_extended_owned _ _ _ _ RulesExtension)|exact(proj1(permanent_extended_owned _ _ _ _ Extension))|exact(permanent_extended_growth _ _ _ _ Extension)]. }
 destruct(ind_rec_stores _ _ _ _ _ Tail)as[Signal[Memory LastLocals]].
 subst cvValues;cbn[heap setLocs setLoc hd tl]in Memory.
 cbn[locals setLocs setLoc hd tl Nat.eqb]in Memory,Signal.
 rewrite CvLocals,CvBase,CvRuleBase,CvRuleCount in Memory;rewrite CvLocals,CvBase in Signal.
 assert(LastPreserved:PermanentPreserved(heap installed)(heap last)q(W 9)).
 { rewrite Memory;apply permanent_words_preserved;[exact InstalledOwned|cbn[indRecTailWords List.length];change(U(W 9))with 9;lia]. }
 assert(LastRules:PermanentOwned(heap last)lo(mul(W 11)count)).
 { eapply permanent_owned_growth;[exact InstalledRules|exact(proj1(permanent_preserved_owned _ _ _ _ LastPreserved))|rewrite(permanent_preserved_header _ _ _ _ LastPreserved);lia]. }
 assert(Same:readWord(heap last)(tier0 68)(add(add q(W 1))(W 1))=readWord(heap installed)(tier0 68)(add(add q(W 1))(W 1))).
 { rewrite add_assoc;change(add(W 1)(W 1))with(W 2);rewrite Memory.
   apply(permanent_words_outside _ _ q(W 9)5 2 InstalledOwned);cbn[indRecTailWords List.length];change(U(W 9))with 9;lia. }
 assert(LastAbove:PermanentRecAbove(heap last)q(U q)).
 { split;[intros pool PoolRead;rewrite Same in PoolRead;exact(Above pool PoolRead)|].
   assert(BaseRead:readWord(heap last)(tier0 68)(add q(W 7))=lo).
   { rewrite Memory;apply(permanent_words_value _ _ q(W 9)5 2 lo InstalledOwned);[cbn[indRecTailWords List.length];change(U(W 9))with 9;lia|reflexivity]. }
   assert(CountRead':readWord(heap last)(tier0 68)(add q(W 8))=count).
   { rewrite Memory;apply(permanent_words_value _ _ q(W 9)5 3 count InstalledOwned);[cbn[indRecTailWords List.length];change(U(W 9))with 9;lia|reflexivity]. }
   intros actualBase actualCount BaseEq CountEq;rewrite BaseRead in BaseEq;rewrite CountRead' in CountEq;subst actualBase actualCount.
   split;[exact CountBound|split;[exact LastRules|lia]]. }
 subst signal;cbn[retVal]in Returned;subst returned final;cbn[heap].
 exists q;split;[reflexivity|split;[exact Base|exact LastAbove]].
Qed.
Print Assumptions checker_inductive_rec_allocated_above.
'''
def main():
 parser=argparse.ArgumentParser(description=__doc__);parser.add_argument('output',type=Path);args=parser.parse_args()
 args.output.mkdir(parents=True,exist_ok=True);(args.output/'AguaCheckerFrontInductiveRecAbove.v').write_text(TEXT)
 print('Generated actual recursor allocation and reachable-footprint separation.')
if __name__=='__main__':main()
