#!/usr/bin/env python3
"""Preserve the complete frontend state across actual expected-K computation."""
import argparse
from pathlib import Path
TEXT=r'''
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import Syntax ScanTypes ExportC X64Words AguaL AguaLArenaNameGraph AguaLFrontTenSourceState AguaLFrontEightSourceState
 AguaLTemporaryLevelMemory AguaLTemporaryLevelSourceState AguaLFrontInductiveKCode AguaLFrontInductiveRecCheckCode
 AguaLFrontInductiveTypeVector AguaLFrontInductiveExprVector AguaLFrontInductiveCtorVector AguaLFrontInductiveOrderResult AguaLFrontInductiveOrderMemory
 AguaCheckerFrontInductiveK AguaCheckerSourceProgram.
Import ListNotations ScanTypes X64Words AguaL AguaLArenaNameGraph AguaLFrontTenSourceState AguaLFrontEightSourceState
 AguaLTemporaryLevelMemory AguaLTemporaryLevelSourceState AguaLFrontInductiveKCode AguaLFrontInductiveRecCheckCode
 AguaLFrontInductiveTypeVector AguaLFrontInductiveExprVector AguaLFrontInductiveCtorVector AguaLFrontInductiveOrderResult AguaLFrontInductiveOrderMemory.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram invoke exec.
Theorem checker_inductive_k_retained names levels lists graph persistent scratch fuel s typeBase exprBase output budget records tys listed ctorBase allCtors pointers ctors
 handles nameHandles levelHandles raw returned final:
 TenSourceState names levels lists graph persistent scratch(heap s)handles nameHandles levelHandles raw->nameScratchOpen names=false->
 TypeVector(heap s)typeBase records->ExprVector levels(heap s)exprBase tys->List.length tys=List.length records->
 Forall2(fun record values=>List.length(typeCtors record)=List.length values)records listed->
 CtorVector(heap s)ctorBase allCtors->Forall2(CtorPointer ctorBase allCtors)pointers ctors->OrderPrefix(heap s)output pointers->
 List.length pointers=List.length(List.concat listed)->Z.of_nat(List.length records)<wordModulus->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"vi_k_expected"[typeBase;W(Z.of_nat(List.length records));exprBase;output;budget]s=Ok(returned,final)->
 locals final=locals s/\TenSourceState names levels lists graph persistent scratch(heap final)handles nameHandles levelHandles raw/\
 TemporaryLevelFrame(heap s)(heap final)/\returned=[recKWord(ExportC.kExpected tys listed ctors)].
Proof.
 intros State Closed Types Exprs Length Listed Ctors Pointers Prefix Count Bound Run.
 pose proof State as[[Shared Pool NameBounds LitBounds ListBounds Lists Observed Stores Consts ExprIds LevelIds NameIds]Literals].
 destruct(checker_inductive_k_expected fuel names levels graph s typeBase exprBase output budget records tys listed ctorBase allCtors pointers ctors returned final
 Shared Closed Observed Types Exprs Length Listed Ctors Pointers Prefix Count Bound Run)as[Locals[Frame[After Returned]]].
 split;[exact Locals|split;[|split;assumption]].
 eapply temporary_level_source_state;try exact State;try exact Frame;reflexivity.
Qed.
Print Assumptions checker_inductive_k_retained.
'''
def main():
 parser=argparse.ArgumentParser(description=__doc__);parser.add_argument('output',type=Path);args=parser.parse_args()
 args.output.mkdir(parents=True,exist_ok=True);(args.output/'AguaCheckerFrontInductiveKRetained.v').write_text(TEXT)
 print('Generated complete frontend retention through original expected-K.')
if __name__=='__main__':main()
