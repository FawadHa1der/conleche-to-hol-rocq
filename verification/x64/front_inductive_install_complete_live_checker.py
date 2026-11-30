#!/usr/bin/env python3
"""Prove the complete original inductive block installer and permanent/row lifetime."""
import argparse
from pathlib import Path
TEXT=r'''
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import Syntax Frontend ScanTypes ExportC X64Words AguaL AguaLArenaMemory AguaLStage AguaLFirstCallAccepted AguaLWordStoreFrame
 AguaLFrontTenSourceState AguaLFrontUtf8State AguaLFrontParamPutRoom AguaLFrontParamPutPrefix
 AguaLFrontInductivePermanentOwnership AguaLFrontInductivePermanentGeometry AguaLFrontInductivePermanentExtension
 AguaLFrontInductiveOrderResult AguaLFrontInductiveRecLimits AguaLFrontInductiveInstallState AguaLFrontInductiveInstallCode AguaLFrontInductiveInstallGuards
 AguaLFrontInductiveInstallBlockCalls AguaLFrontInductiveRowMeaning AguaLFrontDeclPushGeometry AguaLFrontInductiveCtorCheckArithmetic
 AguaCheckerSourceProgram AguaCheckerFrontInductiveInstallFrame AguaCheckerFrontInductiveAllocator AguaCheckerFrontInductiveInstallTailLive.
Import ListNotations ScanTypes X64Words AguaL AguaLArenaMemory AguaLStage AguaLFirstCallAccepted AguaLWordStoreFrame
 AguaLFrontTenSourceState AguaLFrontUtf8State AguaLFrontParamPutRoom AguaLFrontParamPutPrefix
 AguaLFrontInductivePermanentOwnership AguaLFrontInductivePermanentGeometry AguaLFrontInductivePermanentExtension
 AguaLFrontInductiveOrderResult AguaLFrontInductiveRecLimits AguaLFrontInductiveInstallState AguaLFrontInductiveInstallCode AguaLFrontInductiveInstallGuards
 AguaLFrontInductiveInstallBlockCalls AguaLFrontInductiveRowMeaning AguaLFrontDeclPushGeometry AguaLFrontInductiveCtorCheckArithmetic.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram exec invoke U W add.
From ConLeche Require Import AguaLFrontInductiveLiveRow.
Import AguaLFrontInductiveLiveRow.
Theorem checker_inductive_install_complete_live names levels lists graph persistent scratch fuel s typeBase typeCount types ctorBase ctors orderBase ctorCount pointers ordered recBase recCount recs parameterWord params returned final handles nameHandles levelHandles raw rich:
 ParamReady(heap s)->
 InstallationInputs names levels lists graph persistent scratch handles nameHandles levelHandles raw typeBase types ctorBase ctors orderBase pointers recBase recs(heap s)->
 Utf8State raw rich->Forall2(CtorPointer ctorBase ctors)pointers ordered->Forall RecLimits recs->
 U typeCount=Z.of_nat(List.length types)->U ctorCount=Z.of_nat(List.length ordered)->U recCount=Z.of_nat(List.length recs)->U parameterWord=Z.of_nat params->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"install_ind_d"[typeBase;typeCount;orderBase;ctorCount;recBase;recCount;parameterWord]s=Ok(returned,final)->
 returned=[W 0]/\locals final=locals s/\ParamReady(heap final)/\
 TenSourceState names levels lists graph persistent scratch(heap final)handles nameHandles levelHandles raw/\
 U(readWord(heap s)(tier0 68)(W 0))<=U(readWord(heap final)(tier0 68)(W 0))/\
 ParamPrefix(heap s)(heap final)(readWord(heap s)(tier0 68)(W 0))/\
 exists infos row lower,ExportC.indBlockOf(ExportC.stateLk rich)types ordered recs params=inr(DeclInd infos params)/\
 List.length infos=(List.length types+List.length ordered+List.length recs)%nat/\
 ld64(heap s)(tier0 67)(W 0)=Ok row/\U row<1152921504606846976/\readWord(heap final)(tier0 67)(W 0)=add row(W 1)/\
 LivePermanentIndRow levels(heap final)row lower infos params/\
 (forall old field,U old<U row->0<=field<8->readWord(heap final)(tier0 67)(declField old field)=readWord(heap s)(tier0 67)(declField old field)).
Proof.
 intros Ready Inputs Utf8 Pointers Limits TypeCount CtorCount RecCount Params Run.
 pose proof(@invoke_locals _ _ _ _ _ _ _ Run)as Locals.
 destruct fuel as[|fuel];[exfalso;exact(invoke_zero_rejected _ _ _ _ _ _ Run)|].
 apply invoke_body with(fd:=exactInstallInd)in Run;[|exact checker_install_ind_d_lookup].
 destruct Run as[signal[last[Body[Returned Final]]]].
 rewrite exec_unroll in Body;change(body exactInstallInd)with installIndBody in Body.
 set(initial:=AguaL.State(heap s)(localsInit[typeBase;typeCount;orderBase;ctorCount;recBase;recCount;parameterWord]))in *.
 destruct(install_ind_counts _ _ _ _ _ Body)as[TypeSmall[CtorSmall[RecSmall Allocate]]].
 change(U typeCount<4294967296)in TypeSmall;change(U ctorCount<4294967296)in CtorSmall;change(U recCount<4294967296)in RecSmall.
 destruct(install_ind_sum typeCount ctorCount recCount TypeSmall CtorSmall RecSmall)as[Sum SumSmall].
 assert(TotalBound:Z.of_nat(List.length types+List.length ordered+List.length recs)<wordModulus)by(rewrite TypeCount,CtorCount,RecCount in SumSmall;lia).
 assert(TotalWord:U(W(Z.of_nat(List.length types+List.length ordered+List.length recs)))=Z.of_nat(List.length types+List.length ordered+List.length recs))by(rewrite U_W,Z.mod_small;[reflexivity|lia]).
 assert(TypeWord:W(Z.of_nat(List.length types))=typeCount)by(rewrite <-TypeCount;apply W_U).
 assert(CtorWord:W(Z.of_nat(List.length ordered))=ctorCount)by(rewrite <-CtorCount;apply W_U).
 assert(RecWord:W(Z.of_nat(List.length recs))=recCount)by(rewrite <-RecCount;apply W_U).
 assert(SumWord:add(add typeCount ctorCount)recCount=W(Z.of_nat(List.length types+List.length ordered+List.length recs))).
 { rewrite <-TypeWord,<-CtorWord,<-RecWord,!natural_words_add;reflexivity. }
 destruct(install_block_allocate AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)initial signal last Allocate)as(values&allocated&AllocCall&Tail).
 cbn[initial locals localsInit nth]in AllocCall;rewrite SumWord in AllocCall.
 destruct(checker_inductive_alloc_ready fuel initial(W(Z.of_nat(List.length types+List.length ordered+List.length recs)))values allocated Ready AllocCall)
 as[AllocatedLocals[q[Values[Base[Header[AllocatedReady[Written[Arrays Prefix]]]]]]]].
 subst values;set(tailStart:=setLocs allocated[7%nat][q])in *.
 assert(AllocatedFrame:WordStoreFrame[68]%nat(heap s)(heap allocated)).
 { exact(permanent_parameter_frame _ _ Written Arrays). }
 pose proof(installation_inputs_frame names levels lists graph persistent scratch handles nameHandles levelHandles raw typeBase types ctorBase ctors orderBase pointers recBase recs _ _ AllocatedFrame Inputs)as AllocatedInputs.
 assert(Owned:PermanentOwned(heap allocated)q(W(Z.of_nat(List.length types+List.length ordered+List.length recs)))).
 { eapply permanent_allocated;[exact AllocatedReady|exact Base|exact Header]. }
 assert(T0:locals tailStart 0=typeBase)by(unfold tailStart;cbn[setLocs setLoc hd tl locals Nat.eqb];rewrite AllocatedLocals;reflexivity).
 assert(T1:locals tailStart 1=W(Z.of_nat(List.length types)))by(unfold tailStart;cbn[setLocs setLoc hd tl locals Nat.eqb];rewrite AllocatedLocals;cbn[initial locals localsInit nth];symmetry;exact TypeWord).
 assert(T2:locals tailStart 2=orderBase)by(unfold tailStart;cbn[setLocs setLoc hd tl locals Nat.eqb];rewrite AllocatedLocals;reflexivity).
 assert(T3:locals tailStart 3=W(Z.of_nat(List.length ordered)))by(unfold tailStart;cbn[setLocs setLoc hd tl locals Nat.eqb];rewrite AllocatedLocals;cbn[initial locals localsInit nth];symmetry;exact CtorWord).
 assert(T4:locals tailStart 4=recBase)by(unfold tailStart;cbn[setLocs setLoc hd tl locals Nat.eqb];rewrite AllocatedLocals;reflexivity).
 assert(T5:locals tailStart 5=W(Z.of_nat(List.length recs)))by(unfold tailStart;cbn[setLocs setLoc hd tl locals Nat.eqb];rewrite AllocatedLocals;cbn[initial locals localsInit nth];symmetry;exact RecWord).
 assert(T6:locals tailStart 6=parameterWord)by(unfold tailStart;cbn[setLocs setLoc hd tl locals Nat.eqb];rewrite AllocatedLocals;reflexivity).
 assert(T7:locals tailStart 7=q)by reflexivity.
 destruct(checker_inductive_install_tail_live names levels lists graph persistent scratch fuel tailStart q typeBase types ctorBase ctors orderBase pointers ordered recBase recs parameterWord params signal last handles nameHandles levelHandles raw rich AllocatedInputs Utf8 Pointers Limits TotalBound Owned Params T0 T1 T2 T3 T4 T5 T6 T7 Tail)
 as[Signal[LastSource[LastOwned(infos&row&installed&Source&Length&Extension&Array&Row&Small&RowHeader&Meaning&Old)]]].
 assert(DeclarationArray:words(heap allocated)(tier0 67)=words(heap s)(tier0 67)).
 { apply(word_store_arrays _ _ _ AllocatedFrame);cbn[arr tier0 List.In];intuition discriminate. }
 assert(RowBefore:ld64(heap s)(tier0 67)(W 0)=Ok row).
 { change(ld64(heap allocated)(tier0 67)(W 0)=Ok row)in Row;unfold ld64 in Row|-*;rewrite DeclarationArray in Row;exact Row. }
 assert(OldBefore:forall old field,U old<U row->0<=field<8->readWord(heap last)(tier0 67)(declField old field)=readWord(heap s)(tier0 67)(declField old field)).
 { intros old field Older Field;rewrite(Old old field Older Field);change(readWord(heap allocated)(tier0 67)(declField old field)=readWord(heap s)(tier0 67)(declField old field));unfold readWord;rewrite DeclarationArray;reflexivity. }
 assert(LastHeader:readWord(heap last)(tier0 68)(W 0)=readWord installed(tier0 68)(W 0)).
 { unfold readWord;rewrite Array;reflexivity. }
 assert(Growth:U(readWord(heap s)(tier0 68)(W 0))<=U(readWord(heap last)(tier0 68)(W 0))).
 { rewrite LastHeader;pose proof(permanent_extended_growth _ _ _ _ Extension)as Growth;change(heap tailStart)with(heap allocated)in Growth;cbn[initial heap]in Header;pose proof(U_range(W(Z.of_nat(List.length types+List.length ordered+List.length recs))))as Size;lia. }
 assert(OldPermanent:ParamPrefix(heap s)(heap last)(readWord(heap s)(tier0 68)(W 0))).
 { intros location Bound.
   assert(Read:readWord(heap last)(tier0 68)location=readWord installed(tier0 68)location)by(unfold readWord;rewrite Array;reflexivity).
   rewrite Read,(permanent_extended_prefix _ _ _ _ Extension location).
   - exact(Prefix location Bound).
   - change(heap tailStart)with(heap allocated);cbn[initial heap]in Header;pose proof(U_range(W(Z.of_nat(List.length types+List.length ordered+List.length recs))));lia.
   - left;cbn[initial heap]in Base;rewrite Base;lia. }
 subst signal final;cbn[retVal]in Returned;cbn[heap].
 split;[exact Returned|split;[exact Locals|split;[exact(proj1 LastOwned)|split;[exact LastSource|split;[exact Growth|split;[exact OldPermanent|]]]]]].
 exists infos,row,(U q+Z.of_nat(List.length types+List.length ordered+List.length recs));split;[exact Source|split;[exact Length|split;[exact RowBefore|split;[exact Small|split;[exact RowHeader|split;[exact Meaning|exact OldBefore]]]]]].
Qed.
Print Assumptions checker_inductive_install_complete_live.
'''
def main():
 parser=argparse.ArgumentParser(description=__doc__);parser.add_argument('output',type=Path);args=parser.parse_args()
 args.output.mkdir(parents=True,exist_ok=True);(args.output/'AguaCheckerFrontInductiveInstallCompleteLive.v').write_text(TEXT)
 print('Generated complete original install_ind_d source semantics and old-record lifetime.')
if __name__=='__main__':main()
