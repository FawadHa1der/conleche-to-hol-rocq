#!/usr/bin/env python3
'Bind complete original constructor-name flattening to source maps and physical vector lifetimes.'
import argparse,hashlib
from pathlib import Path
from embed_checker import read_program
from grow_clear_checker import ROOT,SOURCE_SHA
TEXT=r'''
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Arith.PeanoNat micromega.Lia.
From ConLeche Require Import ScanTypes Frontend ExportC X64Words AguaL AguaLArenaMemory AguaLWordStoreFrame AguaLFrontTenSourceState AguaLFrontNameMeaning AguaLFrontDeclMeaningFrame
 AguaLFrontInductiveWorkCode AguaLFrontInductiveWorkSegment AguaLFrontInductiveTypeVector AguaLFrontInductiveNameVectorSearch
 AguaLFrontInductiveMapCode AguaLFrontInductiveMapSource AguaLFrontInductiveMapState AguaLInductiveMapFresh
 AguaLFrontInductiveListedCode AguaLFrontInductiveListedSource AguaLFrontInductiveVectorLifetime AguaLInductiveListed
 AguaCheckerFrontInductiveMap AguaCheckerFrontInductiveWorkspace AguaCheckerSourceProgram @PARTS@.
Import ListNotations ScanTypes X64Words AguaL AguaLArenaMemory AguaLWordStoreFrame AguaLFrontTenSourceState AguaLFrontNameMeaning AguaLFrontDeclMeaningFrame
 AguaLFrontInductiveWorkCode AguaLFrontInductiveWorkSegment AguaLFrontInductiveTypeVector AguaLFrontInductiveNameVectorSearch
 AguaLFrontInductiveMapCode AguaLFrontInductiveMapSource AguaLFrontInductiveMapState AguaLInductiveMapFresh
 AguaLFrontInductiveListedCode AguaLFrontInductiveListedSource AguaLFrontInductiveVectorLifetime AguaLInductiveListed.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Theorem checker_inductive_listed_ids_definition:AguaCheckerSourceFn@IDS@=exactViIdsGo.
Proof. vm_compute;reflexivity. Qed.
Theorem checker_inductive_listed_go_definition:AguaCheckerSourceFn@GO@=exactViListedGo.
Proof. vm_compute;reflexivity. Qed.
Theorem checker_inductive_listed_definition:AguaCheckerSourceFn@LISTED@=exactViListed.
Proof. vm_compute;reflexivity. Qed.
Theorem checker_inductive_listed_ids_lookup:lookup AguaCheckerSourceProgram "vi_ids_go"=Some exactViIdsGo.
Proof. rewrite <-checker_inductive_listed_ids_definition;vm_compute;reflexivity. Qed.
Theorem checker_inductive_listed_go_lookup:lookup AguaCheckerSourceProgram "vi_listed_go"=Some exactViListedGo.
Proof. rewrite <-checker_inductive_listed_go_definition;vm_compute;reflexivity. Qed.
Theorem checker_inductive_listed_lookup:lookup AguaCheckerSourceProgram "vi_listed"=Some exactViListed.
Proof. rewrite <-checker_inductive_listed_definition;vm_compute;reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram exec invoke U W.
Theorem checker_inductive_map_output_fresh fuel s base count stride offset kind returned final:
 WorkReady(heap s)71->invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"vi_map"[base;count;stride;offset;kind]s=Ok(returned,final)->
 exists output,returned=[output;count]/\U output=U(readWord(heap s)(tier0 71)(W 0))+1.
Proof. apply map_output_fresh;[exact checker_inductive_map_lookup|exact(checker_work_allocate_lookup false)]. Qed.
Theorem checker_inductive_map_growth fuel s base count stride offset kind returned final output vectorWords:
 WorkReady(heap s)71->invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"vi_map"[base;count;stride;offset;kind]s=Ok(returned,final)->
 returned=[output;count]->WorkSegment(heap final)71 output vectorWords->
 U(readWord(heap s)(tier0 71)(W 0))<=U(readWord(heap final)(tier0 71)(W 0)).
Proof.
 intros Ready Run Returned Segment.
 destruct(checker_inductive_map_output_fresh fuel s base count stride offset kind returned final Ready Run)as[fresh[Result Base]].
 rewrite Returned in Result;injection Result as Same;subst fresh.
 exact(segment_fresh_growth(heap s)(heap final)output vectorWords Base Segment).
Qed.
Theorem checker_inductive_listed_names names levels lists graph persistent scratch fuel s base records returned final handles nameHandles levelHandles raw:
 TenSourceState names levels lists graph persistent scratch(heap s)handles nameHandles levelHandles raw->WorkReady(heap s)71->
 TypeVector(heap s)base records->Z.of_nat(List.length records)<wordModulus->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"vi_listed"[base;W(Z.of_nat(List.length records))]s=Ok(returned,final)->
 locals final=locals s/\TenSourceState names levels lists graph persistent scratch(heap final)handles nameHandles levelHandles raw/\WorkReady(heap final)71/\
 TypeVector(heap final)base records/\U(readWord(heap s)(tier0 71)(W 0))<=U(readWord(heap final)(tier0 71)(W 0))/\
 exists output listed vectorWords,U output=U(readWord(heap s)(tier0 71)(W 0))+1/\returned=[output;W(Z.of_nat(List.length(List.concat listed)))]/\
 ExportC.mapM(fun record=>ExportC.mapM(ExportC.name(ExportC.stateLk raw))(typeCtors record))records=inr listed/\
 List.length listed=List.length records/\NameVector(heap final)output(List.concat listed)/\List.length vectorWords=List.length(List.concat listed)/\
 WorkSegment(heap final)71 output vectorWords/\Z.of_nat(List.length(List.concat listed))<wordModulus/\
 WordStoreFrame[71]%nat(heap s)(heap final)/\WorkPrefix(heap s)(heap final)71(readWord(heap s)(tier0 71)(W 0)).
Proof.
 intros State Ready Records CountBound Run.
 destruct(inductive_listed AguaCheckerSourceProgram(fun m=>TenSourceState names levels lists graph persistent scratch m handles nameHandles levelHandles raw)(table_get(st_names raw))FrontNameMeaning
 checker_inductive_listed_lookup checker_inductive_listed_go_lookup checker_inductive_listed_ids_lookup checker_work_push_lookup(checker_work_allocate_lookup false)
 (checker_inductive_map_names_getter names levels lists graph persistent scratch handles nameHandles levelHandles raw)
 (fun m after Frame Before=>map_source_state names levels lists graph persistent scratch m after handles nameHandles levelHandles raw Frame Before)
 (fun m after Before After Frame=>declaration_name_frame names levels lists graph persistent scratch m after handles nameHandles levelHandles raw Before After)
 fuel s base records returned final State Ready Records CountBound Run)
 as[Locals[FinalState[FinalReady[Growth[output[listed[vectorWords[Base[Returned[Decoded[Meanings[Segment[FlatBound[Frame Prefix]]]]]]]]]]]]]].
 split;[exact Locals|split;[exact FinalState|split;[exact FinalReady|split]]].
 - exact(type_vector_list_growth(heap s)(heap final)base records Records FinalReady Growth Prefix Frame).
 - split;[exact Growth|exists output,listed,vectorWords;split;[exact Base|split;[exact Returned|split]]].
   + apply listed_lookup_source;exact Decoded.
   + split;[symmetry;eapply paired_length;exact Decoded|split].
     * exact(mapped_segment_meaning FrontNameMeaning(heap final)output vectorWords(List.concat listed)Meanings Segment).
     * split;[eapply paired_length;exact Meanings|split;[exact Segment|split;[exact FlatBound|split;assumption]]].
Qed.
Print Assumptions checker_inductive_map_growth.
Print Assumptions checker_inductive_listed_names.
'''
def main():
 parser=argparse.ArgumentParser(description=__doc__);parser.add_argument('output',type=Path);args=parser.parse_args()
 source=ROOT/'con-agua-hol-light/artifact/staged/checker.prog'
 if hashlib.sha256(source.read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 _,functions=read_program(source)
 indices={key:next(i for i,f in enumerate(functions)if f[0]==name)for key,name in [('IDS','vi_ids_go'),('GO','vi_listed_go'),('LISTED','vi_listed')]}
 text=TEXT.replace('@PARTS@',' '.join(f'AguaCheckerSourcePart{i:03d}'for i in sorted({n//32 for n in indices.values()})))
 for key,index in indices.items():text=text.replace('@'+key+'@',f'{index:04d}')
 args.output.mkdir(parents=True,exist_ok=True);(args.output/'AguaCheckerFrontInductiveListed.v').write_text(text)
 print('Generated exact original listed-name flattening and map output ownership.')
if __name__=='__main__':main()
