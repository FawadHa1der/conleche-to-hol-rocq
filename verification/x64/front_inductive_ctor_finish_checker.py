#!/usr/bin/env python3
"""Connect original vi_ctor expression/telescope checks to exact source counts."""
import argparse,hashlib
from pathlib import Path
from embed_checker import read_program
from grow_clear_checker import ROOT,SOURCE_SHA
TEXT=r'''
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import Syntax Frontend ScanTypes ExportC X64Words X64CompilerBin AguaL AguaLArenaMemory
 AguaLFrontIdGet AguaLFrontSourcePayloadNatural AguaLFrontTenSourceState AguaLFrontEightSourceState
 AguaLFrontInductiveCtorStored AguaLFrontInductiveCtorLimits AguaLFrontInductiveCtorCheckCode
 AguaLFrontInductiveCtorCheckArithmetic AguaCheckerSourceProgram @PARTS@
 AguaCheckerFrontInductiveGetterMeaning AguaCheckerInductiveTelescope.
Import ListNotations X64Words X64CompilerBin AguaL AguaLArenaMemory ScanTypes AguaLFrontIdGet AguaLFrontSourcePayloadNatural
 AguaLFrontTenSourceState AguaLFrontEightSourceState AguaLFrontInductiveCtorStored AguaLFrontInductiveCtorLimits
 AguaLFrontInductiveCtorCheckCode AguaLFrontInductiveCtorCheckArithmetic.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Theorem checker_inductive_ctor_definition:AguaCheckerSourceFn@CTOR@=exactViCtor.
Proof. vm_compute;reflexivity. Qed.
Theorem checker_inductive_ctor_lookup:lookup AguaCheckerSourceProgram "vi_ctor"=Some exactViCtor.
Proof. rewrite <-checker_inductive_ctor_definition;vm_compute;reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram exec invoke U W add sub eqb ld64.
Theorem checker_inductive_ctor_finish names levels lists graph persistent scratch fuel s pointer record params budget
 handles nameHandles levelHandles raw signal final:
 TenSourceState names levels lists graph persistent scratch(heap s)handles nameHandles levelHandles raw->
 CtorStored(heap s)pointer record->CtorLimits record->Z.of_nat params<1000000000000000000->
 locals s 10=pointer->locals s 3=W(Z.of_nat params)->locals s 4=budget->
 step AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)viCtorFinish s=Ok(signal,final)->
 heap final=heap s/\signal=Returned[pointer]/\exists value,
 table_get(st_exprs raw)(cvType(ctorCV record))=Some value/\
 (params+ctorNumFields record=ExportC.indPiTeleLen value)%nat.
Proof.
 intros State Stored Limits ParamBound Pointer Params Budget Run.
 pose proof State as[[Shared Pool NameBounds LiteralBounds ListBounds Lists Observed Stores Consts Exprs Levels Names]Literals].
 pose proof(Stored 7%nat ltac:(lia))as TypeField;cbn[CtorFieldStored ctorFieldValue ctorFieldOffset]in TypeField.
 destruct TypeField as[TypeRead TypeBound].
 change(readWord(heap s)(tier0 70)(add pointer(W 2))=W(Z.of_nat(cvType(ctorCV record))))in TypeRead.
 pose proof(Stored 5%nat ltac:(lia))as CountField;cbn[CtorFieldStored ctorFieldValue ctorFieldOffset]in CountField.
 destruct CountField as[CountRead CountBound].
 change(readWord(heap s)(tier0 70)(add pointer(W 4))=W(Z.of_nat(ctorNumFields record)))in CountRead.
 unfold viCtorFinish in Run;cbn[step evalE evalC evalCmp evalBin evalArgs bind]in Run;rewrite Pointer in Run.
 destruct(ld64(heap s)(tier0 70)(add pointer(W 2)))as[id|error]eqn:TypeLoad;cbn[bind]in Run;[|discriminate].
 pose proof(front_id_ld64 _ _ _ _ TypeLoad)as Id;rewrite TypeRead in Id;subst id.
 destruct(invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"expr_get"[W(Z.of_nat(cvType(ctorCV record)))]s)
 as[[values after]|error]eqn:Getter;cbn[bind]in Run;[|discriminate].
 destruct(checker_inductive_expr_get_meaning names levels lists graph persistent scratch fuel s _ _ values after
 handles nameHandles levelHandles raw State(natural_value_word _ TypeBound)Getter)
 as[After[handle[value[Values[Lookup[Readback Fit]]]]]].
 subst after values;cbn[setLocs setLoc heap locals Nat.eqb hd tl]in Run;rewrite Budget in Run.
 destruct(invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"ind_pi_tele_len"[budget;handle](setLoc s 12 handle))
 as[[values after]|error]eqn:Telescope;cbn[bind]in Run;[|discriminate].
 destruct(checker_inductive_telescope_readback fuel levels graph(setLoc s 12 handle)budget handle value values after Observed Readback Telescope)
 as[After[Values Depth]].
 subst after values;cbn[setLocs setLoc heap locals Nat.eqb hd tl]in Run;rewrite Pointer,Params in Run.
 destruct(ld64(heap s)(tier0 70)(add pointer(W 4)))as[count|error]eqn:CountLoad;cbn[bind]in Run;[|discriminate].
 pose proof(front_id_ld64 _ _ _ _ CountLoad)as Count;rewrite CountRead in Count;subst count.
 destruct(eqb(add(W(Z.of_nat params))(W(Z.of_nat(ctorNumFields record))))(W(Z.of_nat(ExportC.indPiTeleLen value))))eqn:Equal;
 cbn[bind]in Run;[|discriminate].
 injection Run as Signal Final;subst signal final;split;[reflexivity|split;[rewrite Pointer;reflexivity|]].
 exists value;split;[exact Lookup|eapply ctor_fields_exact;[exact ParamBound|exact Limits|pose proof(U_range budget);lia|exact Equal]].
Qed.
Print Assumptions checker_inductive_ctor_finish.
'''
def main():
 parser=argparse.ArgumentParser(description=__doc__);parser.add_argument('output',type=Path);args=parser.parse_args()
 source=ROOT/'con-agua-hol-light/artifact/staged/checker.prog'
 if hashlib.sha256(source.read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 _,functions=read_program(source);index=next(i for i,f in enumerate(functions)if f[0]=='vi_ctor')
 text=TEXT.replace('@PARTS@',f'AguaCheckerSourcePart{index//32:03d}').replace('@CTOR@',f'{index:04d}')
 args.output.mkdir(parents=True,exist_ok=True);(args.output/'AguaCheckerFrontInductiveCtorFinish.v').write_text(text)
 print('Generated original vi_ctor expression/telescope continuation with exact source count equality.')
if __name__=='__main__':main()
