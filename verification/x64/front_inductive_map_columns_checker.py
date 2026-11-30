#!/usr/bin/env python3
'Derive the original validator map inputs from actual parsed type and constructor records.'
import argparse,hashlib
from pathlib import Path
from grow_clear_checker import ROOT,SOURCE_SHA
TEXT=r'''

From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Arith.PeanoNat micromega.Lia.
From ConLeche Require Import ScanTypes Frontend ExportC X64Words AguaL AguaLArenaMemory AguaLWordStoreFrame AguaLFrontTenSourceState
 AguaLFrontInductiveWorkCode AguaLFrontInductiveWorkSegment AguaLFrontInductiveTypeVector AguaLFrontInductiveCtorVector
 AguaLFrontInductiveNameVectorSearch AguaLFrontInductiveExprVector AguaLFrontInductiveMapCode AguaLFrontInductiveMapSource AguaLFrontInductiveMapColumns
 AguaCheckerFrontInductiveMap AguaCheckerSourceProgram.
Import ListNotations ScanTypes X64Words AguaL AguaLArenaMemory AguaLWordStoreFrame AguaLFrontTenSourceState
 AguaLFrontInductiveWorkCode AguaLFrontInductiveWorkSegment AguaLFrontInductiveTypeVector AguaLFrontInductiveCtorVector
 AguaLFrontInductiveNameVectorSearch AguaLFrontInductiveExprVector AguaLFrontInductiveMapCode AguaLFrontInductiveMapSource AguaLFrontInductiveMapColumns.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram exec invoke U W.

Theorem checker_inductive_map_type_names names levels lists graph persistent scratch fuel s base records returned final handles nameHandles levelHandles raw:
 TenSourceState names levels lists graph persistent scratch(heap s)handles nameHandles levelHandles raw->WorkReady(heap s)71->
 TypeVector(heap s)base records->Z.of_nat(List.length records)<wordModulus->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"vi_map"[base;W(Z.of_nat(List.length records));W 11;W 0;viMapKind false]s=Ok(returned,final)->
 locals final=locals s/\TenSourceState names levels lists graph persistent scratch(heap final)handles nameHandles levelHandles raw/\WorkReady(heap final)71/\
 exists output values vectorWords,returned=[output;W(Z.of_nat(List.length records))]/\
 ExportC.mapM(fun record=>ExportC.name(ExportC.stateLk raw)(cvName(typeCV record)))records=inr values/\List.length values=List.length records/\
 NameVector(heap final)output values/\List.length vectorWords=List.length values/\WorkSegment(heap final)71 output vectorWords/\
 WordStoreFrame[71]%nat(heap s)(heap final)/\WorkPrefix(heap s)(heap final)71(readWord(heap s)(tier0 71)(W 0)).
Proof.
 intros State Ready Records CountBound Run.
 rewrite <-(map_length(fun record=>cvName(typeCV record))records)in Run.
 destruct(checker_inductive_map_names names levels lists graph persistent scratch fuel s base(W 11)(W 0)(map(fun record=>cvName(typeCV record))records)returned final handles nameHandles levelHandles raw State Ready
 (type_name_column(heap s)base records Records)ltac:(rewrite map_length;exact CountBound)Run)
 as[Locals[FinalState[FinalReady[output[values[vectorWords[Returned[Source[Count[Vector[WordsCount[Segment[Frame Prefix]]]]]]]]]]]]].
 rewrite map_length in Returned,Count;rewrite mapped_lookup_projection in Source.
 split;[exact Locals|split;[exact FinalState|split;[exact FinalReady|]]].
 exists output,values,vectorWords;split;[exact Returned|split;[exact Source|split;[exact Count|split;[exact Vector|split;[exact WordsCount|split;[exact Segment|split;assumption]]]]]].
Qed.
Print Assumptions checker_inductive_map_type_names.

Theorem checker_inductive_map_type_expressions names levels lists graph persistent scratch fuel s base records returned final handles nameHandles levelHandles raw:
 TenSourceState names levels lists graph persistent scratch(heap s)handles nameHandles levelHandles raw->WorkReady(heap s)71->
 TypeVector(heap s)base records->Z.of_nat(List.length records)<wordModulus->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"vi_map"[base;W(Z.of_nat(List.length records));W 11;W 2;viMapKind true]s=Ok(returned,final)->
 locals final=locals s/\TenSourceState names levels lists graph persistent scratch(heap final)handles nameHandles levelHandles raw/\WorkReady(heap final)71/\
 exists output values vectorWords,returned=[output;W(Z.of_nat(List.length records))]/\
 ExportC.mapM(fun record=>ExportC.expr(ExportC.stateLk raw)(cvType(typeCV record)))records=inr values/\List.length values=List.length records/\
 (ExprVector levels)(heap final)output values/\List.length vectorWords=List.length values/\WorkSegment(heap final)71 output vectorWords/\
 WordStoreFrame[71]%nat(heap s)(heap final)/\WorkPrefix(heap s)(heap final)71(readWord(heap s)(tier0 71)(W 0)).
Proof.
 intros State Ready Records CountBound Run.
 rewrite <-(map_length(fun record=>cvType(typeCV record))records)in Run.
 destruct(checker_inductive_map_expressions names levels lists graph persistent scratch fuel s base(W 11)(W 2)(map(fun record=>cvType(typeCV record))records)returned final handles nameHandles levelHandles raw State Ready
 (type_expression_column(heap s)base records Records)ltac:(rewrite map_length;exact CountBound)Run)
 as[Locals[FinalState[FinalReady[output[values[vectorWords[Returned[Source[Count[Vector[WordsCount[Segment[Frame Prefix]]]]]]]]]]]]].
 rewrite map_length in Returned,Count;rewrite mapped_lookup_projection in Source.
 split;[exact Locals|split;[exact FinalState|split;[exact FinalReady|]]].
 exists output,values,vectorWords;split;[exact Returned|split;[exact Source|split;[exact Count|split;[exact Vector|split;[exact WordsCount|split;[exact Segment|split;assumption]]]]]].
Qed.
Print Assumptions checker_inductive_map_type_expressions.

Theorem checker_inductive_map_ctor_names names levels lists graph persistent scratch fuel s base records returned final handles nameHandles levelHandles raw:
 TenSourceState names levels lists graph persistent scratch(heap s)handles nameHandles levelHandles raw->WorkReady(heap s)71->
 CtorVector(heap s)base records->Z.of_nat(List.length records)<wordModulus->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"vi_map"[base;W(Z.of_nat(List.length records));W 10;W 0;viMapKind false]s=Ok(returned,final)->
 locals final=locals s/\TenSourceState names levels lists graph persistent scratch(heap final)handles nameHandles levelHandles raw/\WorkReady(heap final)71/\
 exists output values vectorWords,returned=[output;W(Z.of_nat(List.length records))]/\
 ExportC.mapM(fun record=>ExportC.name(ExportC.stateLk raw)(cvName(ctorCV record)))records=inr values/\List.length values=List.length records/\
 NameVector(heap final)output values/\List.length vectorWords=List.length values/\WorkSegment(heap final)71 output vectorWords/\
 WordStoreFrame[71]%nat(heap s)(heap final)/\WorkPrefix(heap s)(heap final)71(readWord(heap s)(tier0 71)(W 0)).
Proof.
 intros State Ready Records CountBound Run.
 rewrite <-(map_length(fun record=>cvName(ctorCV record))records)in Run.
 destruct(checker_inductive_map_names names levels lists graph persistent scratch fuel s base(W 10)(W 0)(map(fun record=>cvName(ctorCV record))records)returned final handles nameHandles levelHandles raw State Ready
 (ctor_name_column(heap s)base records Records)ltac:(rewrite map_length;exact CountBound)Run)
 as[Locals[FinalState[FinalReady[output[values[vectorWords[Returned[Source[Count[Vector[WordsCount[Segment[Frame Prefix]]]]]]]]]]]]].
 rewrite map_length in Returned,Count;rewrite mapped_lookup_projection in Source.
 split;[exact Locals|split;[exact FinalState|split;[exact FinalReady|]]].
 exists output,values,vectorWords;split;[exact Returned|split;[exact Source|split;[exact Count|split;[exact Vector|split;[exact WordsCount|split;[exact Segment|split;assumption]]]]]].
Qed.
Print Assumptions checker_inductive_map_ctor_names.
'''
def main():
 parser=argparse.ArgumentParser(description=__doc__);parser.add_argument('output',type=Path);args=parser.parse_args()
 source=ROOT/'con-agua-hol-light/artifact/staged/checker.prog'
 if hashlib.sha256(source.read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 args.output.mkdir(parents=True,exist_ok=True);(args.output/'AguaCheckerFrontInductiveMapColumns.v').write_text(TEXT)
 print('Generated actual type-name, type-expression and constructor-name vector construction.')
if __name__=='__main__':main()
