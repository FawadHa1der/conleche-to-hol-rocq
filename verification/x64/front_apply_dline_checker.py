#!/usr/bin/env python3
"""Bind complete ordinary declaration-line routing and application to the pinned original source."""
import argparse, hashlib
from pathlib import Path
from grow_clear_checker import ROOT, SOURCE_SHA
from embed_checker import read_program
TEXT=r'''
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import ScanTypes ScanCursorResult ScanFastLineLoop X64Words AguaL AguaLRestoreStep
 AguaLFrontInputList AguaLFrontApplyDLineCode AguaLFrontApplyDLineSlots AguaLFrontSourceDeclLineReader
 AguaLFrontDeclCoreFields AguaLFrontDeclRecordKind AguaLFrontDeclRoutingPayload AguaLFrontDeclMetadataSource
 AguaCheckerSourceProgram AguaCheckerFrontDeclLineSource @PART@.
Import ListNotations ScanTypes ScanCursorResult X64Words AguaL AguaLRestoreStep AguaLFrontInputList
 AguaLFrontApplyDLineCode AguaLFrontApplyDLineSlots AguaLFrontSourceDeclLineReader AguaLFrontDeclCoreFields
 AguaLFrontDeclRecordKind AguaLFrontDeclRoutingPayload AguaLFrontDeclMetadataSource.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Theorem checker_apply_dline_definition:AguaCheckerSourceFn@INDEX@=exactApplyDLine.
Proof. vm_compute;reflexivity. Qed.
Theorem checker_apply_dline_lookup:lookup AguaCheckerSourceProgram "apply_dline"=Some exactApplyDLine.
Proof. rewrite <-checker_apply_dline_definition;vm_compute;reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram exec invoke U W word byte.
Theorem checker_apply_dline_source_calls fuel s start record ending returned final:
 Z.of_nat(List.length(bytes(heap s)243))+4<wordModulus->OrdinaryDeclaration record->
 ScanFastLineLoop.scanLineLoop(frontInput(heap s))start true 0 0 LPAbsent=Success(LRDecl record)ending->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram(Datatypes.S fuel))"apply_dline"[W(Z.of_nat start)]s=Ok(returned,final)->
 returned=[W 0]/\exists kind values pushed,OrdinaryRecordKind kind record/\
 DeclarationPayload(heap s)(declarationRoutedPayload(ordinaryTag kind)values)record/\
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"apply_decl"
 (declarationRoutedPayload(ordinaryTag kind)values)s=Ok(pushed,final).
Proof.
 intros Size Ordinary Source Run;unfold invoke at 1 in Run;rewrite checker_apply_dline_lookup in Run.
 change(restoreStep AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)applyDLineBody s(localsInit[W(Z.of_nat start)])=Ok(returned,final))in Run.
 unfold applyDLineBody in Run.
 rewrite(restore_call AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)
 [1%nat;2%nat;3%nat;4%nat;5%nat;6%nat;7%nat;8%nat]"rec_decl_line"[Var 0]applyDLineTail s
 (localsInit[W(Z.of_nat start)])[W(Z.of_nat start)]eq_refl)in Run.
 destruct(invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"rec_decl_line"[W(Z.of_nat start)]s)
 as[[values after]|error]eqn:Read;cbn[bind]in Run;[|discriminate].
 destruct(checker_rec_decl_line_source fuel s start record ending values after Size Ordinary Source Read)
 as[After[kind[Kind[Tag Payload]]]];subst after.
 rewrite(dline_ordinary_tail AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)s(localsInit[W(Z.of_nat start)])values kind Tag)in Run.
 destruct(invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"apply_decl"
 (declarationRoutedPayload(ordinaryTag kind)values)s)as[[pushed after]|error]eqn:Apply;cbn[bind]in Run;[|discriminate].
 injection Run as Returned Final;subst returned final;split;[reflexivity|exists kind,values,pushed;split;[exact Kind|split]].
 - apply declaration_routed_payload;exact Payload.
 - exact Apply.
Qed.
Print Assumptions checker_apply_dline_source_calls.
'''
def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);args=p.parse_args()
    source=ROOT/'con-agua-hol-light/artifact/staged/checker.prog'
    if hashlib.sha256(source.read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
    _,functions=read_program(source);index=next(i for i,f in enumerate(functions)if f[0]=='apply_dline')
    args.output.mkdir(parents=True,exist_ok=True)
    (args.output/'AguaCheckerFrontApplyDLine.v').write_text(TEXT.replace('@PART@',f'AguaCheckerSourcePart{index//32:03d}').replace('@INDEX@',f'{index:04d}'))
    print('Generated actual enclosing declaration-line source routing and derived application call.')
if __name__=='__main__':main()
