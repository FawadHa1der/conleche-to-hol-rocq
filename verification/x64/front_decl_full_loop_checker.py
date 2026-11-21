#!/usr/bin/env python3
"""Complete actual declaration object extraction with source-required core and all metadata."""
import argparse,hashlib
from pathlib import Path
from grow_clear_checker import ROOT,SOURCE_SHA
TEXT=r'''
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage Scan ScanTypes ScanCursor ScanCursorObject ScanCursorResult
 AguaLArenaPoolReadback AguaLFrontInputList AguaLFrontDeclCorePayload AguaLFrontDeclCoreFields AguaLFrontDeclCoreObjectState AguaLFrontDeclMetadataPayload AguaLFrontDeclFullObjectState
 AguaLFrontDeclObjectPayloadCode AguaLFrontSourceObjectPrefix AguaLFrontSourcePayloadNatural AguaLFrontSourceConstantPayload
 AguaCheckerSourceProgram AguaCheckerFrontDeclPayload AguaCheckerFrontDeclFullObject.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage ScanTypes ScanCursorObject ScanCursorResult
 AguaLArenaPoolReadback AguaLFrontInputList AguaLFrontDeclCorePayload AguaLFrontDeclCoreFields AguaLFrontDeclCoreObjectState AguaLFrontDeclMetadataPayload AguaLFrontDeclFullObjectState
 AguaLFrontDeclObjectPayloadCode AguaLFrontSourceObjectPrefix AguaLFrontSourcePayloadNatural AguaLFrontSourceConstantPayload.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram word byte U W eqb declObjectPayloadIteration.
Theorem checker_decl_object_loop_full fuel kind m i want seen source result ending s signal final:
 Z.of_nat(List.length(AguaL.bytes m 243))+4<wordModulus->CoreObjectFrame m i want s->
 FullObjectPayload m kind seen(localDeclCore s)(localDeclMetadata s)source->
 successOnly(scanLoop(ordinaryFields kind)(ordinaryRequired kind)(frontInput m)i want seen source)=Some(result,ending)->
 exec AguaCheckerSourceProgram fuel declObjectPayloadLoop s=Ok(signal,final)->
 heap final=m/\exists values,signal=Returned values/\
 hd(W 0)values=W(Z.of_nat ending)/\exists finalSeen,
 Nat.land finalSeen(ordinaryRequired kind)=ordinaryRequired kind/\
 FullObjectPayload m kind finalSeen(declCoreSlots values)(declMetadataSlots values)result.
Proof.
 revert i want seen source s signal final;induction fuel as[|fuel IH];intros i want seen source s signal final Size Frame Related Source Run;[discriminate|].
 cbn[exec declObjectPayloadLoop step evalC evalCmp evalE bind]in Run.
 change(eqb(W 0)(W 0))with true in Run;cbn[bind]in Run.
 destruct(step AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)declObjectPayloadIteration s)
 as[[q mid]|error]eqn:Iteration;cbn[bind]in Run;[|discriminate].
 destruct(checker_decl_object_iteration_full fuel kind m i want seen source result ending s q mid Size Frame Related Source Iteration)
 as[Heap Post].
 destruct q.
 - destruct Post as[nextIndex[nextSeen[next[NextFrame[NextPayload NextSource]]]]].
   exact(IH nextIndex false nextSeen next mid signal final Size NextFrame NextPayload NextSource Run).
 - contradiction.
 - injection Run as Signal Final;subst signal final;split;[exact Heap|exists l;split;[reflexivity|exact Post]].
Qed.
Local Opaque declObjectPayloadLoop.
Theorem checker_rec_decl_obj_source_full fuel kind s start result ending values final:
 Z.of_nat(List.length(AguaL.bytes(heap s)243))+4<wordModulus->
 scanObject(ordinaryFields kind)(ordinaryRequired kind)Scan.initialDecl(frontInput(heap s))start=Success result ending->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"rec_decl_obj"[W(Z.of_nat start)]s=Ok(values,final)->
 final=s/\hd(W 0)values=W(Z.of_nat ending)/\exists seen,
 Nat.land seen(ordinaryRequired kind)=ordinaryRequired kind/\
 FullObjectPayload(heap final)kind seen(declCoreSlots values)(declMetadataSlots values)result.
Proof.
 intros Size Source Run;unfold scanObject in Source.
 destruct(Nat.eqb(ScanCursor.byteAt(frontInput(heap s))start)123);[|discriminate].
 apply invoke_body with(fd:=exactDeclObjectPayload)in Run;[|exact checker_rec_decl_obj_lookup].
 destruct Run as[signal[last[Body[Values Final]]]];destruct fuel as[|fuel];[discriminate|].
 cbn[exec exactDeclObjectPayload body declObjectPayloadBody step evalE evalArgs bind locals localsInit nth]in Body.
 match type of Body with
 |context[step ?program ?interpreter declObjectPayloadLoop ?ready]=>
  assert(Frame:CoreObjectFrame(heap s)(Datatypes.S start)true ready)
   by(constructor;cbn[setLoc heap locals Nat.eqb evalBin];try reflexivity;rewrite add_word_constants;f_equal;lia);
  assert(Related:FullObjectPayload(heap s)kind 0(localDeclCore ready)(localDeclMetadata ready)Scan.initialDecl)
   by(apply full_object_initial);
  destruct(step program interpreter declObjectPayloadLoop ready)as[[r mid]|error]eqn:Loop;cbn[bind]in Body;[|discriminate];
  destruct(checker_decl_object_loop_full(Datatypes.S fuel)kind(heap s)(Datatypes.S start)true 0 Scan.initialDecl result ending ready r mid
   Size Frame Related ltac:(rewrite Source;reflexivity)Loop)
  as[Heap[returned[Signal[Header Payload]]]]
 end.
 subst r;injection Body as Signal Last;subst signal last;cbn[retVal]in Values;subst values final.
 split;[rewrite Heap;destruct s;reflexivity|split;[exact Header|cbn[heap];rewrite Heap;exact Payload]].
Qed.
Theorem checker_rec_decl_obj_required_full fuel kind s start result ending values final:
 Z.of_nat(List.length(AguaL.bytes(heap s)243))+4<wordModulus->
 scanObject(ordinaryFields kind)(ordinaryRequired kind)Scan.initialDecl(frontInput(heap s))start=Success result ending->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"rec_decl_obj"[W(Z.of_nat start)]s=Ok(values,final)->
 final=s/\hd(W 0)values=W(Z.of_nat ending)/\
 NaturalValue(nth 1 values(W 0))(cvName(Scan.declCV result))/\
 ListPointer(heap final)(nth 2 values(W 0))(cvLevelParams(Scan.declCV result))/\
 NaturalValue(nth 3 values(W 0))(cvType(Scan.declCV result))/\
 NaturalValue(nth 4 values(W 0))(Scan.declValue result)/\
 DeclMetadataPayload kind(declMetadataSlots values)result.
Proof.
 intros Size Source Run.
 destruct(checker_rec_decl_obj_source_full fuel kind s start result ending values final Size Source Run)
 as[Final[Header[seen[Required[Related Metadata]]]]].
 destruct(decl_core_required(heap final)(ordinaryParamBit kind)seen(ordinaryRequired kind)(declCoreSlots values)result
  (proj2(ordinary_parameter_required kind))Required Related)as[Name[TypeValue[Value Params]]].
 split;[exact Final|split;[exact Header|split;[exact Name|split;[exact Params|split;[exact TypeValue|split;[exact Value|exact Metadata]]]]]].
Qed.
Print Assumptions checker_rec_decl_obj_required_full.
'''
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 if hashlib.sha256((ROOT/'con-agua-hol-light/artifact/staged/checker.prog').read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerFrontDeclFullLoop.v').write_text(TEXT)
 print('Generated complete original declaration object/source payload extraction.')
if __name__=='__main__':main()
