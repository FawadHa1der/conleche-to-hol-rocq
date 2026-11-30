#!/usr/bin/env python3
"""Compose actual block traversals and declaration publication in literal source order."""
import argparse
from pathlib import Path
TEXT=r'''
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import Syntax Frontend ScanTypes ExportC X64Words AguaL AguaLArenaMemory AguaLWordStoreFrame AguaLFrontTenSourceState AguaLFrontUtf8State
 AguaLFrontInductivePermanentOwnership AguaLFrontInductivePermanentExtension AguaLFrontInductiveOrderResult AguaLFrontInductiveRecLimits
 AguaLFrontInductiveInstallState AguaLFrontInductiveInstallCode AguaLFrontInductiveInstallBlockCalls AguaLFrontInductiveInstallTableCalls
 AguaLFrontInductiveInstallInfoArray AguaLFrontInductiveRowMeaning AguaLFrontDeclPushGeometry AguaLFrontInductiveCtorCheckArithmetic
 AguaCheckerSourceProgram AguaCheckerFrontInductiveTablesJoin AguaCheckerFrontInductivePushMeaning.
Import ListNotations ScanTypes X64Words AguaL AguaLArenaMemory AguaLWordStoreFrame AguaLFrontTenSourceState AguaLFrontUtf8State
 AguaLFrontInductivePermanentOwnership AguaLFrontInductivePermanentExtension AguaLFrontInductiveOrderResult AguaLFrontInductiveRecLimits
 AguaLFrontInductiveInstallState AguaLFrontInductiveInstallCode AguaLFrontInductiveInstallBlockCalls AguaLFrontInductiveInstallTableCalls
 AguaLFrontInductiveInstallInfoArray AguaLFrontInductiveRowMeaning AguaLFrontDeclPushGeometry AguaLFrontInductiveCtorCheckArithmetic.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram exec invoke U W add.
From ConLeche Require Import AguaLFrontInductiveLiveRow AguaCheckerFrontDeclPush.
Import AguaLFrontInductiveLiveRow.
Theorem checker_inductive_install_tail_live names levels lists graph persistent scratch fuel s destination typeBase types ctorBase ctors orderBase pointers ordered recBase recs parameterWord params signal final handles nameHandles levelHandles raw rich:
 InstallationInputs names levels lists graph persistent scratch handles nameHandles levelHandles raw typeBase types ctorBase ctors orderBase pointers recBase recs(heap s)->
 Utf8State raw rich->Forall2(CtorPointer ctorBase ctors)pointers ordered->Forall RecLimits recs->
 Z.of_nat(List.length types+List.length ordered+List.length recs)<wordModulus->
 PermanentOwned(heap s)destination(W(Z.of_nat(List.length types+List.length ordered+List.length recs)))->
 U parameterWord=Z.of_nat params->
 locals s 0=typeBase->locals s 1=W(Z.of_nat(List.length types))->locals s 2=orderBase->locals s 3=W(Z.of_nat(List.length ordered))->
 locals s 4=recBase->locals s 5=W(Z.of_nat(List.length recs))->locals s 6=parameterWord->locals s 7=destination->
 step AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)installIndTypes s=Ok(signal,final)->
 signal=Returned[W 0]/\TenSourceState names levels lists graph persistent scratch(heap final)handles nameHandles levelHandles raw/\
 PermanentOwned(heap final)destination(W(Z.of_nat(List.length types+List.length ordered+List.length recs)))/\
 exists infos row installed,
 ExportC.indBlockOf(ExportC.stateLk rich)types ordered recs params=inr(DeclInd infos params)/\
 List.length infos=(List.length types+List.length ordered+List.length recs)%nat/\
 PermanentExtension(heap s)installed destination(W(Z.of_nat(List.length types+List.length ordered+List.length recs)))/\
 words(heap final)(tier0 68)=words installed(tier0 68)/\ld64(heap s)(tier0 67)(W 0)=Ok row/\U row<1152921504606846976/\
 readWord(heap final)(tier0 67)(W 0)=add row(W 1)/\
 LivePermanentIndRow levels(heap final)row(U destination+Z.of_nat(List.length types+List.length ordered+List.length recs))infos params/\
 (forall old field,U old<U row->0<=field<8->readWord(heap final)(tier0 67)(declField old field)=readWord(heap s)(tier0 67)(declField old field)).
Proof.
 intros Inputs Utf8 Pointers Limits TotalBound Whole Params L0 L1 L2 L3 L4 L5 L6 L7 Run.
 destruct(install_tables_calls AguaCheckerSourceProgram fuel s signal final Run)
 as(typeValues&typed&ctorValues&ctored&recValues&reced&TypesCall&CtorsCall&RecsCall&PushTail&Kept).
 rewrite L7,L0,L1 in TypesCall;rewrite L7,L1,L2,L3 in CtorsCall;rewrite L7,L1,L3,L4,L5 in RecsCall.
 destruct(checker_inductive_tables_join names levels lists graph persistent scratch fuel s destination typeBase types ctorBase ctors orderBase pointers ordered recBase recs params typeValues typed ctorValues ctored recValues reced handles nameHandles levelHandles raw rich Inputs Utf8 Pointers Limits TotalBound Whole TypesCall CtorsCall RecsCall)
 as[InputsReced[Extension(infos&Source&Length&Meaning)]].
 pose proof InputsReced as RecedInputs;destruct RecedInputs as[StateReced TypeReced CtorReced OrderReced RecReced BytesReced].
 destruct(install_block_push AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)(setLocs reced[8%nat]recValues)signal final PushTail)
 as(pushValues&pushed&PushCall&Signal&Final).
 assert(PushArgs:[W 6;W 0;locals(setLocs reced[8%nat]recValues)7;add(add(locals(setLocs reced[8%nat]recValues)1)(locals(setLocs reced[8%nat]recValues)3))(locals(setLocs reced[8%nat]recValues)5);locals(setLocs reced[8%nat]recValues)6;W 0;W 0;W 0]=
 [W 6;W 0;destination;W(Z.of_nat(List.length types+List.length ordered+List.length recs));parameterWord;W 0;W 0;W 0]).
 { rewrite !Kept by lia;rewrite L7,L1,L3,L5,L6,!natural_words_add;reflexivity. }
 rewrite PushArgs in PushCall.
 assert(Count:U(W(Z.of_nat(List.length types+List.length ordered+List.length recs)))=Z.of_nat(List.length infos)).
 { rewrite Length,U_W,Z.mod_small;[reflexivity|lia]. }
 destruct(checker_inductive_push_meaning names levels lists graph persistent scratch fuel(setLocs reced[8%nat]recValues)destination(W(Z.of_nat(List.length types+List.length ordered+List.length recs)))parameterWord(U destination+Z.of_nat(List.length types+List.length ordered+List.length recs))infos params pushValues pushed handles nameHandles levelHandles raw StateReced Count Params Meaning PushCall)
 as[PushReturned[PushLocals[StatePushed[Array(row&Row&Small&Header&RowMeaning&Old)]]]].
 assert(DeclarationArray:words(heap reced)(tier0 67)=words(heap s)(tier0 67)).
 { apply(word_store_arrays _ _ _(permanent_extended_frame _ _ _ _ Extension));cbn[arr tier0 List.In];intuition discriminate. }
 assert(RowBefore:ld64(heap s)(tier0 67)(W 0)=Ok row).
 { change(ld64(heap reced)(tier0 67)(W 0)=Ok row)in Row;unfold ld64 in Row|-*;rewrite DeclarationArray in Row;exact Row. }
 assert(OldBefore:forall old field,U old<U row->0<=field<8->readWord(heap pushed)(tier0 67)(declField old field)=readWord(heap s)(tier0 67)(declField old field)).
 { intros old field Older Field;rewrite(Old old field Older Field);change(readWord(heap reced)(tier0 67)(declField old field)=readWord(heap s)(tier0 67)(declField old field));unfold readWord;rewrite DeclarationArray;reflexivity. }
 assert(WholePushed:PermanentOwned(heap pushed)destination(W(Z.of_nat(List.length types+List.length ordered+List.length recs)))).
 { eapply permanent_owned_array;[exact Array|exact(permanent_extended_owned _ _ _ _ Extension)]. }

 destruct(checker_decl_push_storage fuel(setLocs reced[8%nat]recValues)(W 6)(W 0)destination(W(Z.of_nat(List.length types+List.length ordered+List.length recs)))parameterWord(W 0)(W 0)(W 0)pushValues pushed PushCall)
 as[_[_[actualRow[ActualRow[_[_[Fields _]]]]]]].
 assert(SameRow:actualRow=row)by congruence;subst actualRow.
 assert(Live:LivePermanentIndRow levels(heap pushed)row(U destination+Z.of_nat(List.length types+List.length ordered+List.length recs))infos params).
 { split;[exact RowMeaning|].
   rewrite(Fields 2 ltac:(lia)),(Fields 3 ltac:(lia));cbn[nth];exact WholePushed. }
 subst final;cbn[heap setLocs setLoc].
 split;[exact Signal|split;[exact StatePushed|split;[exact WholePushed|]]].
 exists infos,row,(heap reced);split;[exact Source|split;[exact Length|split;[exact Extension|split;[exact Array|split;[exact RowBefore|split;[exact Small|split;[exact Header|split;[exact Live|exact OldBefore]]]]]]]].
Qed.
Print Assumptions checker_inductive_install_tail_live.
'''
def main():
 parser=argparse.ArgumentParser(description=__doc__);parser.add_argument('output',type=Path);args=parser.parse_args()
 args.output.mkdir(parents=True,exist_ok=True);(args.output/'AguaCheckerFrontInductiveInstallTailLive.v').write_text(TEXT)
 print('Generated actual source-order block traversal and declaration publication composition.')
if __name__=='__main__':main()
