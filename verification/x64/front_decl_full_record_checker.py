#!/usr/bin/env python3
"""Tie every actual ordinary declaration object payload to the complete typed source record."""
import argparse,hashlib
from pathlib import Path
from grow_clear_checker import ROOT,SOURCE_SHA
TEXT=r'''
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL Scan ScanTypes ScanCursorResult ScanCursorObject
 AguaLFrontInputList AguaLFrontDeclCoreFields AguaLFrontDeclCoreSource AguaLFrontDeclMetadataSource AguaLFrontSourceConstantPayload
 AguaCheckerSourceProgram AguaCheckerFrontDeclFullLoop.
Import ListNotations X64Words AguaL ScanTypes ScanCursorResult ScanCursorObject
 AguaLFrontInputList AguaLFrontDeclCoreFields AguaLFrontDeclCoreSource AguaLFrontDeclMetadataSource AguaLFrontSourceConstantPayload.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram exec invoke U W.
Theorem checker_rec_decl_obj_typed_full fuel kind s start record ending values final:
 Z.of_nat(List.length(AguaL.bytes(heap s)243))+4<wordModulus->
 ordinaryReader kind(frontInput(heap s))start=Success record ending->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"rec_decl_obj"[W(Z.of_nat start)]s=Ok(values,final)->
 final=s/\hd(W 0)values=W(Z.of_nat ending)/\DeclarationPayload(heap final)values record.
Proof.
 intros Size Source Run;rewrite ordinary_reader_generic in Source.
 destruct(scanObject(ordinaryFields kind)(ordinaryRequired kind)Scan.initialDecl(frontInput(heap s))start)
 as[result endpoint|tag bad]eqn:Read;cbn[mapResult]in Source;[|discriminate].
 injection Source as Record Ending;subst record ending.
 destruct(checker_rec_decl_obj_required_full fuel kind s start result endpoint values final Size Read Run)
 as[Final[Header[Name[Params[TypeValue[Value Metadata]]]]]].
 split;[exact Final|split;[exact Header|split;[apply ordinary_finish_core;assumption|apply ordinary_finish_metadata;exact Metadata]]].
Qed.
Print Assumptions checker_rec_decl_obj_typed_full.
'''
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 if hashlib.sha256((ROOT/'con-agua-hol-light/artifact/staged/checker.prog').read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerFrontDeclFullRecord.v').write_text(TEXT)
 print('Generated complete actual typed declaration object payload correspondence.')
if __name__=='__main__':main()
