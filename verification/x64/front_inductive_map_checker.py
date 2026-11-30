#!/usr/bin/env python3
'Bind actual vi_map and vi_map_go to physical source name and expression vectors.'
import argparse,hashlib
from pathlib import Path
from embed_checker import read_program
from grow_clear_checker import ROOT,SOURCE_SHA
TEXT=r'''

From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax Frontend ExportC X64Words AguaL AguaLArenaMemory AguaLWordStoreFrame
 AguaLFrontSourcePayloadNatural AguaLFrontTenSourceState AguaLFrontNameMeaning AguaLFrontDeclRowMeaning AguaLFrontDeclMeaningFrame
 AguaLFrontInductiveWorkCode AguaLFrontInductiveWorkSegment AguaLFrontInductiveNameVectorSearch AguaLFrontInductiveExprVector
 AguaLFrontInductiveMapCode AguaLFrontInductiveMapFields AguaLFrontInductiveMapGetter AguaLFrontInductiveMapSource AguaLFrontInductiveMapState AguaLInductiveMap
 AguaCheckerFrontInductiveGetterMeaning AguaCheckerFrontInductiveWorkspace AguaCheckerSourceProgram @PARTS@.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLWordStoreFrame
 AguaLFrontSourcePayloadNatural AguaLFrontTenSourceState AguaLFrontNameMeaning AguaLFrontDeclRowMeaning AguaLFrontDeclMeaningFrame
 AguaLFrontInductiveWorkCode AguaLFrontInductiveWorkSegment AguaLFrontInductiveNameVectorSearch AguaLFrontInductiveExprVector
 AguaLFrontInductiveMapCode AguaLFrontInductiveMapFields AguaLFrontInductiveMapGetter AguaLFrontInductiveMapSource AguaLFrontInductiveMapState AguaLInductiveMap.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Theorem checker_inductive_map_definition:AguaCheckerSourceFn@MAP@=exactViMap.
Proof. vm_compute;reflexivity. Qed.
Theorem checker_inductive_map_go_definition:AguaCheckerSourceFn@GO@=exactViMapGo.
Proof. vm_compute;reflexivity. Qed.
Theorem checker_inductive_map_lookup:lookup AguaCheckerSourceProgram "vi_map"=Some exactViMap.
Proof. rewrite <-checker_inductive_map_definition;vm_compute;reflexivity. Qed.
Theorem checker_inductive_map_go_lookup:lookup AguaCheckerSourceProgram "vi_map_go"=Some exactViMapGo.
Proof. rewrite <-checker_inductive_map_go_definition;vm_compute;reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram exec invoke U W.

Lemma checker_inductive_map_names_getter names levels lists graph persistent scratch handles nameHandles levelHandles raw:
 MapGetterCorrect AguaCheckerSourceProgram false (fun m=>TenSourceState names levels lists graph persistent scratch m handles nameHandles levelHandles raw)(table_get(st_names raw))FrontNameMeaning.
Proof.
 intros fuel s id index returned final State Natural Run.
 destruct(checker_inductive_name_get_meaning names levels lists graph persistent scratch fuel s id index returned final handles nameHandles levelHandles raw State Natural Run)
 as[Final[handle[value[Returned[Decode[Meaning Bound]]]]]].
 split;[exact Final|exists handle,value;split;[exact Returned|split;assumption]].
Qed.
Theorem checker_inductive_map_names names levels lists graph persistent scratch fuel s base stride offset ids returned final handles nameHandles levelHandles raw:
 TenSourceState names levels lists graph persistent scratch(heap s)handles nameHandles levelHandles raw->
 WorkReady(heap s)71->MapFields(heap s)base stride offset ids->Z.of_nat(List.length ids)<wordModulus->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"vi_map"[base;W(Z.of_nat(List.length ids));stride;offset;viMapKind false]s=Ok(returned,final)->
 locals final=locals s/\TenSourceState names levels lists graph persistent scratch(heap final)handles nameHandles levelHandles raw/\WorkReady(heap final)71/\
 exists output values vectorWords,returned=[output;W(Z.of_nat(List.length ids))]/\
 ExportC.mapM(ExportC.name(ExportC.stateLk raw))ids=inr values/\List.length values=List.length ids/\
 NameVector(heap final)output values/\List.length vectorWords=List.length values/\WorkSegment(heap final)71 output vectorWords/\
 WordStoreFrame[71]%nat(heap s)(heap final)/\WorkPrefix(heap s)(heap final)71(readWord(heap s)(tier0 71)(W 0)).
Proof.
 intros State Ready Fields CountBound Run.
 destruct(inductive_map AguaCheckerSourceProgram false (fun m=>TenSourceState names levels lists graph persistent scratch m handles nameHandles levelHandles raw)(table_get(st_names raw))FrontNameMeaning
 checker_inductive_map_lookup checker_inductive_map_go_lookup checker_work_push_lookup(checker_work_allocate_lookup false)
 (checker_inductive_map_names_getter names levels lists graph persistent scratch handles nameHandles levelHandles raw)
 (fun m after Frame Before=>map_source_state names levels lists graph persistent scratch m after handles nameHandles levelHandles raw Frame Before)
 (fun m after Before After Frame=>declaration_name_frame names levels lists graph persistent scratch m after handles nameHandles levelHandles raw Before After)
 fuel s base stride offset ids returned final State Ready Fields CountBound Run)
 as[Locals[FinalState[FinalReady[output[values[vectorWords[Returned[Decoded[Meanings[Segment[Frame Prefix]]]]]]]]]]].
 split;[exact Locals|split;[exact FinalState|split;[exact FinalReady|]]].
 exists output,values,vectorWords;split;[exact Returned|split].
 - apply mapped_lookup_source;exact Decoded.
 - split;[symmetry;eapply paired_length;exact Decoded|split].
   + exact(mapped_segment_meaning FrontNameMeaning(heap final)output vectorWords values Meanings Segment).
   + split;[eapply paired_length;exact Meanings|split;[exact Segment|split;assumption]].
Qed.
Print Assumptions checker_inductive_map_names.

Lemma checker_inductive_map_expressions_getter names levels lists graph persistent scratch handles nameHandles levelHandles raw:
 MapGetterCorrect AguaCheckerSourceProgram true (fun m=>TenSourceState names levels lists graph persistent scratch m handles nameHandles levelHandles raw)(table_get(st_exprs raw))(FullExpressionReadback levels).
Proof.
 intros fuel s id index returned final State Natural Run.
 destruct(checker_inductive_expr_get_meaning names levels lists graph persistent scratch fuel s id index returned final handles nameHandles levelHandles raw State Natural Run)
 as[Final[handle[value[Returned[Decode[Meaning Bound]]]]]].
 split;[exact Final|exists handle,value;split;[exact Returned|split;assumption]].
Qed.
Theorem checker_inductive_map_expressions names levels lists graph persistent scratch fuel s base stride offset ids returned final handles nameHandles levelHandles raw:
 TenSourceState names levels lists graph persistent scratch(heap s)handles nameHandles levelHandles raw->
 WorkReady(heap s)71->MapFields(heap s)base stride offset ids->Z.of_nat(List.length ids)<wordModulus->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"vi_map"[base;W(Z.of_nat(List.length ids));stride;offset;viMapKind true]s=Ok(returned,final)->
 locals final=locals s/\TenSourceState names levels lists graph persistent scratch(heap final)handles nameHandles levelHandles raw/\WorkReady(heap final)71/\
 exists output values vectorWords,returned=[output;W(Z.of_nat(List.length ids))]/\
 ExportC.mapM(ExportC.expr(ExportC.stateLk raw))ids=inr values/\List.length values=List.length ids/\
 (ExprVector levels)(heap final)output values/\List.length vectorWords=List.length values/\WorkSegment(heap final)71 output vectorWords/\
 WordStoreFrame[71]%nat(heap s)(heap final)/\WorkPrefix(heap s)(heap final)71(readWord(heap s)(tier0 71)(W 0)).
Proof.
 intros State Ready Fields CountBound Run.
 destruct(inductive_map AguaCheckerSourceProgram true (fun m=>TenSourceState names levels lists graph persistent scratch m handles nameHandles levelHandles raw)(table_get(st_exprs raw))(FullExpressionReadback levels)
 checker_inductive_map_lookup checker_inductive_map_go_lookup checker_work_push_lookup(checker_work_allocate_lookup false)
 (checker_inductive_map_expressions_getter names levels lists graph persistent scratch handles nameHandles levelHandles raw)
 (fun m after Frame Before=>map_source_state names levels lists graph persistent scratch m after handles nameHandles levelHandles raw Frame Before)
 (fun m after Before After Frame=>declaration_expression_frame names levels lists graph persistent scratch m after handles nameHandles levelHandles raw Before After)
 fuel s base stride offset ids returned final State Ready Fields CountBound Run)
 as[Locals[FinalState[FinalReady[output[values[vectorWords[Returned[Decoded[Meanings[Segment[Frame Prefix]]]]]]]]]]].
 split;[exact Locals|split;[exact FinalState|split;[exact FinalReady|]]].
 exists output,values,vectorWords;split;[exact Returned|split].
 - apply mapped_lookup_source;exact Decoded.
 - split;[symmetry;eapply paired_length;exact Decoded|split].
   + exact(mapped_segment_meaning (FullExpressionReadback levels)(heap final)output vectorWords values Meanings Segment).
   + split;[eapply paired_length;exact Meanings|split;[exact Segment|split;assumption]].
Qed.
Print Assumptions checker_inductive_map_expressions.
'''
def main():
 parser=argparse.ArgumentParser(description=__doc__);parser.add_argument('output',type=Path);args=parser.parse_args()
 source=ROOT/'con-agua-hol-light/artifact/staged/checker.prog'
 if hashlib.sha256(source.read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 _,functions=read_program(source)
 indices={key:next(i for i,f in enumerate(functions)if f[0]==name)for key,name in [('MAP','vi_map'),('GO','vi_map_go')]}
 text=TEXT.replace('@PARTS@',' '.join(f'AguaCheckerSourcePart{i:03d}'for i in sorted({n//32 for n in indices.values()})))
 for key,index in indices.items():text=text.replace('@'+key+'@',f'{index:04d}')
 args.output.mkdir(parents=True,exist_ok=True);(args.output/'AguaCheckerFrontInductiveMap.v').write_text(text)
 print('Generated exact original map construction with physical source name and expression vectors.')
if __name__=='__main__':main()
