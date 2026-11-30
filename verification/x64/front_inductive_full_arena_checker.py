#!/usr/bin/env python3
"""Append the actual inductive front_line result to the unified complete declaration arena."""
import argparse
from pathlib import Path
from front_line_source_arena_checker import HEADER
TEXT=r'''
From ConLeche Require Import ExportC AguaLArenaMemory AguaLFrontTenSourceState AguaLFrontUtf8State AguaLFrontDeclUtf8Append
 AguaLFrontInductiveTypeCheckSource AguaLFrontParamPutRoom AguaLFrontInductiveWorkCode AguaLFrontIdGet AguaLFrontDeclPushGeometry
 AguaLFrontInductiveMixedFrame AguaLFrontInductiveReadbackFrame AguaLFrontFullDeclarationRow AguaLFrontFullDeclarationFrame
 AguaLFrontFullDeclarationArena AguaLFrontFullDeclarationUtf8 AguaCheckerFrontInductiveWholeLineFlag.
Import AguaLArenaMemory AguaLFrontTenSourceState AguaLFrontUtf8State AguaLFrontDeclUtf8Append
 AguaLFrontInductiveTypeCheckSource AguaLFrontParamPutRoom AguaLFrontInductiveWorkCode AguaLFrontIdGet AguaLFrontDeclPushGeometry
 AguaLFrontInductiveMixedFrame AguaLFrontInductiveReadbackFrame AguaLFrontFullDeclarationRow AguaLFrontFullDeclarationFrame
 AguaLFrontFullDeclarationArena AguaLFrontFullDeclarationUtf8.
Local Opaque U W add.
Theorem checker_inductive_full_arena names levels lists graph persistent scratch fuel s cursor types ctors recs ending returned final
 handles nameHandles levelHandles raw rich:
 ParamReady(heap s)->TenSourceState names levels lists graph persistent scratch(heap s)handles nameHandles levelHandles raw->
 readWord(heap s)(tier0 1)(W 1)=W 0->Utf8State raw rich->FullDeclarationArena levels(heap s)(st_decls raw)->
 Z.of_nat(List.length(AguaL.bytes(heap s)243))+4<wordModulus->WorkSmall(heap s)70->WorkSmall(heap s)71->
 (checkerLineRecBudget(heap s)<=Datatypes.S fuel)%nat->
 ScanFastLineNatural.scanLineFwd(frontInput(heap s))(Z.to_nat(U cursor))=Success(LRDecl(DRInd types ctors recs))ending->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram(Datatypes.S(Datatypes.S fuel)))"front_line"[cursor]s=Ok(returned,final)->
 returned=[W 1;W(Z.of_nat ending)]/\locals final=locals s/\AguaL.bytes(heap final)243=AguaL.bytes(heap s)243/\
 readWord(heap final)(tier0 1)(W 1)=W 0/\ParamReady(heap final)/\
 exists declaration decoded,
 ExportC.applyLine raw(LRDecl(DRInd types ctors recs))=inr(appendDeclaration raw declaration)/\
 ExportC.applyLine rich(LRDecl(DRInd types ctors recs))=inr(appendDeclaration rich decoded)/\
 Utf8State(appendDeclaration raw declaration)(appendDeclaration rich decoded)/\
 TenSourceState names levels lists graph persistent scratch(heap final)handles nameHandles levelHandles(appendDeclaration raw declaration)/\
 FullDeclarationArena levels(heap final)(st_decls(appendDeclaration raw declaration)).
Proof.
 intros Ready State Flag Utf8 Arena Size Small70 Small71 Enough Parsed Run.
 destruct(checker_inductive_whole_line_flag names levels lists graph persistent scratch fuel s cursor types ctors recs ending returned final
 handles nameHandles levelHandles raw rich Ready State Flag Utf8 Size Small70 Small71 Enough Parsed Run)
 as[Returned[Locals[Input[FlagFinal[ReadyFinal[Growth[Prefix(declaration&infos&row&lower&Raw&Rich&Utf8After&After&Count&Row&Small&Header&Meaning&Old)]]]]]]].
 split;[exact Returned|split;[exact Locals|split;[exact Input|split;[exact FlagFinal|split;[exact ReadyFinal|]]]]].
 exists declaration,(DeclInd infos(firstTypeParams types));split;[exact Raw|split;[exact Rich|split;[exact Utf8After|split;[exact After|]]]].
 change(FullDeclarationArena levels(heap final)(st_decls raw++[declaration])).
 assert(Index:fullDeclarationCount(heap s)=row)by(exact(front_id_ld64 _ _ _ _ Row)).
 assert(Readback:InductiveReadbackFrame levels levels(heap s)(heap final)).
 { exact(inductive_mixed_readback names names levels levels lists lists graph graph persistent persistent scratch scratch
   (heap s)(heap final)handles handles nameHandles nameHandles levelHandles levelHandles raw(appendDeclaration raw declaration)
   State After(fun _ _ H=>H)(fun _ _ _ H=>H)(fun _ _ H=>H)(fun _ _ H=>H)). }
 apply(full_declaration_arena_append levels(heap s)(heap final)(st_decls raw)declaration Arena).
 - intros old previous Before Prior;eapply full_declaration_row_prefix;[exact Readback|exact Ready|exact ReadyFinal|exact Prefix|exact Growth| |exact Prior].
   intros field Bound;apply Old;[rewrite <-Index;exact Before|exact Bound].
 - unfold fullDeclarationCount;rewrite Header,decl_count_unsigned by exact Small;rewrite <-Index;reflexivity.
 - rewrite Index;right;exists infos,(firstTypeParams types),lower;split;[|exact Meaning].
   exact(utf8_append_last raw rich declaration(DeclInd infos(firstTypeParams types))Utf8 Utf8After).
Qed.
Print Assumptions checker_inductive_full_arena.
'''
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);args=p.parse_args()
 args.output.mkdir(parents=True,exist_ok=True);(args.output/'AguaCheckerFrontInductiveFullArena.v').write_text(HEADER+TEXT)
 print('Generated complete actual inductive line append retaining the unified full physical declaration arena.')
if __name__=='__main__':main()
