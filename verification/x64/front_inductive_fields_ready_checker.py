#!/usr/bin/env python3
"""Derive actual ind_fields workspace readiness, complete typed arguments and parser limits."""
import argparse,hashlib
from pathlib import Path
from embed_checker import read_program
from grow_clear_checker import ROOT,SOURCE_SHA
TEXT=r'''
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLArenaMemory AguaLWordStoreFrame AguaLFrontInputList ScanTypes ScanCursorResult ScanCursorIndDecl
 AguaLFrontInductiveFieldsCode AguaLFrontInductiveFieldsCalls AguaLFrontInductiveFieldsReturn AguaLFrontInductiveWorkCode AguaLFrontInductiveWorkBlock
 AguaLFrontInductiveRecordOwnership AguaLFrontInductiveRuleVectorFrame AguaLFrontInductiveFieldStoreFrame AguaLFrontInductiveNestedEnvironment
 AguaLFrontInductiveBlockReadback AguaCheckerSourceProgram @PARTS@ AguaCheckerFrontInductiveWorkspace AguaCheckerFrontInductiveBlockObjectAllLimits AguaLFrontInductiveBlockAllLimits.
Import ListNotations X64Words AguaL AguaLStage AguaLArenaMemory AguaLWordStoreFrame AguaLFrontInputList ScanTypes ScanCursorResult
 AguaLFrontInductiveFieldsCode AguaLFrontInductiveFieldsCalls AguaLFrontInductiveFieldsReturn AguaLFrontInductiveWorkCode AguaLFrontInductiveWorkBlock
 AguaLFrontInductiveRecordOwnership AguaLFrontInductiveRuleVectorFrame AguaLFrontInductiveFieldStoreFrame AguaLFrontInductiveNestedEnvironment AguaLFrontInductiveBlockReadback AguaLFrontInductiveBlockAllLimits.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Theorem checker_inductive_fields_ready_definition:AguaCheckerSourceFn@FIELDS@=exactIndFields.
Proof. vm_compute;reflexivity. Qed.
Theorem checker_inductive_fields_ready_lookup:lookup AguaCheckerSourceProgram "ind_fields"=Some exactIndFields.
Proof. rewrite <-checker_inductive_fields_ready_definition;vm_compute;reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram exec invoke U W add.
Theorem checker_inductive_fields_ready fuel s start returned final types ctors recs ending:
 Z.of_nat(List.length(AguaL.bytes(heap s)243))<wordModulus->WorkSmall(heap s)70->WorkSmall(heap s)71->
 ScanCursorIndDecl.scanIndDecl(frontInput(heap s))start=Success(DRInd types ctors recs)ending->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"ind_fields"[W(Z.of_nat start)]s=Ok(returned,final)->
 locals final=locals s/\TypedBlockArguments(heap final)returned types ctors recs/\BlockAllLimits(ctors,recs,types)/\WorkReady(heap final)70/\WorkReady(heap final)71/\WordStoreFrame[70;71]%nat(heap s)(heap final).
Proof.
 intros Size Small70 Small71 Parsed Run.
 apply invoke_body with(fd:=exactIndFields)in Run;[|exact checker_inductive_fields_ready_lookup].
 destruct Run as[signal[last[Body[Returned Final]]]];destruct fuel as[|fuel];[discriminate|].
 change(step AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)indFieldsBody(State(heap s)(localsInit[W(Z.of_nat start)]))=Ok(signal,last))in Body.
 destruct(ind_fields_body_calls _ _ _ _ _ Body)as[resetValues[reset[allocationValues[allocated[objectValues[after[Reset[Allocate[Object Return]]]]]]]]].
 destruct(checker_inductive_workspace_reset fuel(State(heap s)(localsInit[W(Z.of_nat start)]))resetValues reset Small70 Small71 Reset)
 as[ResetValues[ResetLocals[Ready70[Ready71[Header70[Header71 ResetFrame]]]]]].
 subst resetValues;cbn[setLocs hd tl]in Allocate.
 destruct(checker_inductive_workspace_allocate true fuel(setLoc reset 2(W 0))(W 6)allocationValues allocated Ready70 Allocate)
 as[AllocatedLocals[base[AllocatedValues[Base[Header[Ready[AllocatedFrame Prefix]]]]]]].
 change(checkerWorkArray true)with 70%nat in *;cbn[heap setLoc]in Base,Header,AllocatedFrame,Prefix.
 subst allocationValues;cbn[setLocs hd tl]in Object.
 assert(Cursor:locals(setLoc allocated 1 base)0=W(Z.of_nat start)).
 { cbn[locals setLoc Nat.eqb];rewrite AllocatedLocals;cbn[locals setLoc Nat.eqb];rewrite ResetLocals;reflexivity. }
 assert(Pointer:locals(setLoc allocated 1 base)1=base)by reflexivity.
 rewrite Cursor,Pointer in Object.
 assert(Other:~In 71%nat[70%nat])by(cbn;intuition discriminate).
 assert(Lists:WorkReady(heap allocated)71)by(eapply work_ready_frame;[exact AllocatedFrame|exact Other|exact Ready71]).
 assert(Owned:RecordOwned(heap allocated)base(W 6)).
 { split;[exact Ready|eapply work_block_allocated;[exact Base|exact Header]]. }
 assert(InitialFrame:WordStoreFrame[70;71]%nat(heap s)(heap allocated)).
 { eapply word_store_trans;[exact ResetFrame|];eapply word_store_widen;[|exact AllocatedFrame];cbn;intuition. }
 assert(AllocatedSize:Z.of_nat(List.length(AguaL.bytes(heap allocated)243))<wordModulus).
 { rewrite(word_store_bytes _ _ _ InitialFrame);exact Size. }
 assert(AllocatedParsed:ScanCursorIndDecl.scanIndDecl(frontInput(heap allocated))start=Success(DRInd types ctors recs)ending).
 { unfold frontInput;rewrite(word_store_bytes _ _ _ InitialFrame);exact Parsed. }
 destruct(checker_inductive_block_object_all_limits fuel(setLoc allocated 1 base)start base objectValues after types ctors recs ending
 AllocatedSize Owned Lists AllocatedParsed Object)as[ObjectValues[ObjectLocals[Stored[Limits Preserved]]]].
 destruct(ind_fields_return_words _ _ _ _ _ Return)as[Signal Last].
 assert(ReturnBase:locals(setLocs after[2%nat]objectValues)1=base).
 { cbn[setLocs locals setLoc Nat.eqb];rewrite ObjectLocals;reflexivity. }
 rewrite Signal in Returned;cbn[retVal]in Returned;rewrite ReturnBase in Returned.
 subst last final;cbn[heap setLocs setLoc];split;[reflexivity|split].
 - rewrite Returned;unfold indFieldsWords.
   pose proof(block_metadata_readback(heap after)base types ctors recs Stored)as Readback.
   rewrite add_zero in Readback;exact Readback.
 - split;[exact Limits|split;[exact(proj1(nested_owned _ _ _ _ Preserved))|split;[exact(nested_lists _ _ _ _ Preserved)|eapply word_store_trans;[exact InitialFrame|exact(nested_frame _ _ _ _ Preserved)]]]].
Qed.
Print Assumptions checker_inductive_fields_ready.
'''
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 source=ROOT/'con-agua-hol-light/artifact/staged/checker.prog'
 if hashlib.sha256(source.read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 _,functions=read_program(source);index=next(i for i,f in enumerate(functions)if f[0]=='ind_fields')
 text=TEXT.replace('@PARTS@',f'AguaCheckerSourcePart{index//32:03d}').replace('@FIELDS@',f'{index:04d}')
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerFrontInductiveFieldsReady.v').write_text(text)
 print('Generated actual ind_fields readiness, typed arguments and all parser-derived metadata bounds.')
if __name__=='__main__':main()
