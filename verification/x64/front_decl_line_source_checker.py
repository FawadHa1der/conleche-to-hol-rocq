#!/usr/bin/env python3
"""Derive the complete actual declaration line payload from a full direct source line parse."""
import argparse,hashlib
from pathlib import Path
from grow_clear_checker import ROOT,SOURCE_SHA
TEXT=r'''
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLFrontInputList AguaLFrontDeclLineCode
 AguaLFrontDeclCoreObjectState AguaLFrontDeclCoreFields AguaLFrontDeclCoreSource AguaLFrontDeclRecordKind
 AguaLFrontDeclRoutingPayload AguaLFrontDeclMetadataSource AguaLFrontSourceDeclLineReader AguaLFrontSourceDeclLineView
 ScanTypes ScanCursorResult ScanFastLineLoop AguaCheckerSourceProgram AguaCheckerFrontDeclLineClose AguaCheckerFrontDeclLineField.
Import ListNotations X64Words AguaL AguaLStage AguaLFrontInputList AguaLFrontDeclLineCode
 AguaLFrontDeclCoreObjectState AguaLFrontDeclCoreFields AguaLFrontDeclCoreSource AguaLFrontDeclRecordKind
 AguaLFrontDeclRoutingPayload AguaLFrontDeclMetadataSource AguaLFrontSourceDeclLineReader AguaLFrontSourceDeclLineView
 ScanTypes ScanCursorResult.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram exec invoke U W word byte eqb declLineLoop.
Theorem checker_rec_decl_line_source fuel s start record ending values final:
 Z.of_nat(List.length(AguaL.bytes(heap s)243))+4<wordModulus->OrdinaryDeclaration record->
 ScanFastLineLoop.scanLineLoop(frontInput(heap s))start true 0 0 LPAbsent=Success(LRDecl record)ending->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"rec_decl_line"[W(Z.of_nat start)]s=Ok(values,final)->
 final=s/\exists kind,OrdinaryRecordKind kind record/\hd(W 0)values=ordinaryTag kind/\DeclarationPayload(heap final)values record.
Proof.
 intros Size Ordinary Source Run.
 destruct(declaration_line_view _ _ _ _ Ordinary Source)as[kind[position[index[endpoint[closing[Field[Read[Progress[Close End]]]]]]]]].
 pose proof(ordinary_reader_record_kind kind _ _ _ _ Read)as Kind.
 apply invoke_body with(fd:=exactDeclLine)in Run;[|exact checker_decl_line_lookup].
 destruct Run as[signal[last[Body[Values Final]]]];destruct fuel as[|fuel];[discriminate|].
 cbn[exec exactDeclLine body declLineBody step evalE evalArgs bind locals localsInit nth]in Body.
 match type of Body with
 |context[step ?program ?interpreter declLineLoop ?ready]=>
  assert(Frame:CoreObjectFrame(heap s)start true ready)by(constructor;reflexivity);
  destruct(step program interpreter declLineLoop ready)as[[r mid]|error]eqn:Loop;cbn[bind]in Body;[|discriminate];
  destruct(checker_decl_line_field_loop(Datatypes.S fuel)kind(heap s)ready start position index endpoint closing record r mid
   Size Frame Field Read Progress Close Loop)as[Heap[returned[Signal[Tag Payload]]]]
 end.
 subst r;injection Body as Signal Last;subst signal last;cbn[retVal]in Values;subst values final.
 split;[rewrite Heap;destruct s;reflexivity|exists kind;split;[exact Kind|split;[exact Tag|]]].
 cbn[heap];rewrite Heap;exact Payload.
Qed.
Print Assumptions checker_rec_decl_line_source.
'''
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 if hashlib.sha256((ROOT/'con-agua-hol-light/artifact/staged/checker.prog').read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerFrontDeclLineSource.v').write_text(TEXT)
 print('Generated full source line to actual ordinary declaration payload correspondence.')
if __name__=='__main__':main()
