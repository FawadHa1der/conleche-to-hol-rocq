#!/usr/bin/env python3
"""Join every actual source line, including full inductive blocks, into one retained physical arena."""
import argparse
from pathlib import Path
from front_line_source_arena_checker import HEADER
TEXT=r'''
From ConLeche Require Import ExportC AguaLArenaMemory AguaLFrontTenSourceState AguaLFrontUtf8State AguaLFrontFileRecord
 AguaLFrontAllFileRecord AguaLFrontSourceDeclLineReader AguaLFrontParamPutRoom AguaLFrontFullDeclarationArena AguaLFrontDeclUtf8Append
 AguaLFrontInductiveWorkCode AguaLFrontWorkSmallCalls AguaCheckerFrontInitializedScratch
 AguaCheckerFrontWholeMixedRichFullArena AguaCheckerFrontWholeDeclarationFullHistory AguaCheckerFrontBlankSource AguaCheckerFrontInductiveFullArena.
Import AguaLArenaMemory AguaLFrontTenSourceState AguaLFrontUtf8State AguaLFrontFileRecord AguaLFrontAllFileRecord AguaLFrontSourceDeclLineReader
 AguaLFrontParamPutRoom AguaLFrontFullDeclarationArena AguaLFrontDeclUtf8Append AguaLFrontInductiveWorkCode AguaLFrontWorkSmallCalls.
Theorem checker_front_line_all_file names levels lists graph persistent scratch fuel s cursor record ending returned final handles nameHandles levelHandles raw rich:
 Z.of_nat(List.length(AguaL.bytes(heap s)243))+4<wordModulus->
 (checkerLineRecBudget(heap s)<=Datatypes.S(Datatypes.S(Datatypes.S fuel)))%nat->
 ScanFastLineNatural.scanLineFwd(frontInput(heap s))(Z.to_nat(U cursor))=Success(allFileScanLine record)ending->
 TenSourceState names levels lists graph persistent scratch(heap s)handles nameHandles levelHandles raw->
 Utf8State raw rich->ParamReady(heap s)->FullDeclarationArena levels(heap s)(st_decls raw)->
 readWord(heap s)(tier0 1)(W 1)=W 0->WorkSmall(heap s)70->WorkSmall(heap s)71->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram(Datatypes.S(Datatypes.S(Datatypes.S(Datatypes.S fuel)))))"front_line"[cursor]s=Ok(returned,final)->
 readWord(heap final)(tier0 1)(W 1)=W 0/\WorkSmall(heap final)70/\WorkSmall(heap final)71/\
 returned=[W 1;W(Z.of_nat ending)]/\locals final=locals s/\
 exists names' levels' lists' graph' persistent' scratch' handles' nameHandles' levelHandles' raw' rich',
 ExportC.applyLine rich(allFileScanLine record)=inr rich'/\Utf8State raw' rich'/\
 TenSourceState names' levels' lists' graph' persistent' scratch'(heap final)handles' nameHandles' levelHandles' raw'/\
 AguaL.bytes(heap final)243=AguaL.bytes(heap s)243/\
 ParamReady(heap final)/\FullDeclarationArena levels'(heap final)(st_decls raw').
Proof.
 intros Size Enough Parsed Initial Utf8 Ready Arena Flag Small70 Small71 Run.
 split;[eapply checker_front_line_scratch_flag;[exact Flag|exact Run]|].
 split;[eapply work_small_call;[exact Run|exact Small70]|].
 split;[eapply work_small_call;[exact Run|exact Small71]|].
 destruct record as[[record|]|record];cbn[allFileScanLine fileScanLine]in *.
 - exact(checker_front_line_mixed_rich_full_arena names levels lists graph persistent scratch(Datatypes.S(Datatypes.S fuel))s cursor record ending returned final
   handles nameHandles levelHandles raw rich Size Enough Parsed Initial Utf8 Ready Arena Run).
 - rewrite(checker_front_line_blank_source(Datatypes.S(Datatypes.S fuel))s cursor ending Size Enough Parsed)in Run.
   injection Run as Returned Same;subst final;split;[symmetry;exact Returned|split;[reflexivity|]].
   exists names,levels,lists,graph,persistent,scratch,handles,nameHandles,levelHandles,raw,rich.
   split;[reflexivity|split;[exact Utf8|split;[exact Initial|split;[reflexivity|exact(conj Ready Arena)]]]].
 - assert(Kind:OrdinaryDeclaration record\/exists types ctors recs,record=DRInd types ctors recs).
   { destruct record;cbn[OrdinaryDeclaration];eauto. }
   destruct Kind as[Allowed|[types[ctors[recs Same]]]].
   + destruct(checker_front_line_declaration_full_history names levels lists graph persistent scratch fuel s cursor record ending returned final
     handles nameHandles levelHandles raw rich Ready Initial Utf8 Arena Size Allowed Enough Parsed Run)
     as(Returned & Locals & Input & ReadyFinal & declaration & decoded & Applied & Utf8Final & After & ArenaFinal).
     split;[exact Returned|split;[exact Locals|]].
     exists names,levels,lists,graph,persistent,scratch,handles,nameHandles,levelHandles,(appendDeclaration raw declaration),(appendDeclaration rich decoded).
     exact(conj Applied(conj Utf8Final(conj After(conj Input(conj ReadyFinal ArenaFinal))))).
   + subst record;destruct(checker_inductive_full_arena names levels lists graph persistent scratch(Datatypes.S(Datatypes.S fuel))s cursor types ctors recs ending returned final
     handles nameHandles levelHandles raw rich Ready Initial Flag Utf8 Arena Size Small70 Small71 Enough Parsed Run)
     as(Returned & Locals & Input & FlagFinal & ReadyFinal & declaration & decoded & Raw & Applied & Utf8Final & After & ArenaFinal).
     split;[exact Returned|split;[exact Locals|]].
     exists names,levels,lists,graph,persistent,scratch,handles,nameHandles,levelHandles,(appendDeclaration raw declaration),(appendDeclaration rich decoded).
     exact(conj Applied(conj Utf8Final(conj After(conj Input(conj ReadyFinal ArenaFinal))))).
Qed.
Print Assumptions checker_front_line_all_file.
'''
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerFrontWholeAllFile.v').write_text(HEADER+TEXT)
 print('Generated one complete actual source-line endpoint for all declarations and graph updates.')
if __name__=='__main__':main()
