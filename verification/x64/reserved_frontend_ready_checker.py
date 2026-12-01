#!/usr/bin/env python3
"""Connect complete literal reserved initialization to every prelude/frontend entry resource."""
import argparse,hashlib
from pathlib import Path
from grow_clear_checker import ROOT,SOURCE_SHA
TEXT=r'''
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import Frontend X64Words AguaL AguaLArenaMemory AguaLFrontTenSourceState AguaLFrontResetState
 AguaLFrontParamPutRoom AguaLFrontFullDeclarationArena AguaLFrontInductiveWorkCode AguaCheckerSourceProgram AguaCheckerPinStage
 AguaCheckerReservedComplete AguaCheckerReservedFrontendFrames.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLFrontTenSourceState AguaLFrontResetState
 AguaLFrontParamPutRoom AguaLFrontFullDeclarationArena AguaLFrontInductiveWorkCode.
Open Scope string_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram exec invoke U W checkerPinROM.
Theorem checker_reserved_frontend_ready names levels lists graph persistent scratch fuel s values final:
 TenSourceState names levels lists graph persistent scratch(heap s)[][][](clearedSourceState StateD_init)->
 ParamReady(heap s)->FullDeclarationArena levels(heap s)[]->
 readWord(heap s)(tier0 1)(W 1)=W 0->WorkSmall(heap s)70->WorkSmall(heap s)71->
 bytes(heap s)244=checkerPinROM++skipn(List.length checkerPinROM)(bytes(heap s)244)->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"intern_reserved_pins"[]s=Ok(values,final)->
 values=[W 0]/\exists names' levels' lists' graph',
 TenSourceState names' levels' lists' graph' persistent scratch(heap final)[][][](clearedSourceState StateD_init)/\
 ParamReady(heap final)/\FullDeclarationArena levels'(heap final)[]/\
 readWord(heap final)(tier0 1)(W 1)=W 0/\WorkSmall(heap final)70/\WorkSmall(heap final)71/\
 (forall array,bytes(heap final)array=bytes(heap s)array).
Proof.
 intros Before Ready Arena Flag Small70 Small71 Input Run.
 destruct(checker_reserved_complete fuel names levels lists graph persistent scratch s values final[][][](clearedSourceState StateD_init)Before Input Run)
 as(Values & names' & levels' & lists' & graph' & Names & Levels & Lists & Exprs & After & Meanings).
 destruct(checker_reserved_frame "intern_reserved_pins" fuel[]s values final checker_reserved_intern_reserved_pins_member Run)
 as(Rows & Params & FlagFrame & Bytes).
 destruct(checker_reserved_resources "intern_reserved_pins" fuel[]s values final checker_reserved_intern_reserved_pins_member Ready Small70 Small71 Run)
 as(ReadyAfter & Small70After & Small71After).
 split;[exact Values|exists names',levels',lists',graph';split;[exact After|split;[exact ReadyAfter|split]]].
 - destruct Arena as[Count Empty];split.
   + unfold fullDeclarationCount,readWord in *;rewrite Rows;exact Count.
   + intros index declaration Read;destruct index;discriminate.
 - split;[rewrite FlagFrame;exact Flag|split;[exact Small70After|split;[exact Small71After|exact Bytes]]].
Qed.
Print Assumptions checker_reserved_frontend_ready.
'''
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 if hashlib.sha256((ROOT/'con-agua-hol-light/artifact/staged/checker.prog').read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerReservedFrontendReady.v').write_text(TEXT)
 print('Generated full original reserved initializer frontend-resource endpoint.')
if __name__=='__main__':main()
