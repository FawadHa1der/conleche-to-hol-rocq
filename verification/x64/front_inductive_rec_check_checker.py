#!/usr/bin/env python3
"""Prove complete original vi_rec against exact source recursor validation."""
import argparse,hashlib
from pathlib import Path
from embed_checker import read_program
from grow_clear_checker import ROOT,SOURCE_SHA
TEXT=r'''
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import Syntax Frontend ScanTypes ExportC X64Words X64CompilerBin AguaL AguaLStage AguaLArenaMemory
 AguaLArenaNameGraph AguaLArenaNameLevelState AguaLFirstCallAccepted AguaLFrontIdGet
 AguaLFrontTenSourceState AguaLFrontEightSourceState AguaLFrontInductiveNameVectorSearch AguaLFrontInductiveExprVector
 AguaLFrontInductiveRecStored AguaLFrontInductiveRecLimits AguaLFrontInductiveRecCheckCode AguaLFrontInductiveRecChecks
 AguaLFrontInductiveRecSource AguaLFrontInductiveCtorCheckArithmetic AguaCheckerSourceProgram
 AguaCheckerFrontInductiveGetterMeaning AguaCheckerFrontInductiveRecFinish @PARTS@.
Import ListNotations ScanTypes X64Words X64CompilerBin AguaL AguaLStage AguaLArenaMemory AguaLArenaNameGraph AguaLArenaNameLevelState
 AguaLFirstCallAccepted AguaLFrontIdGet AguaLFrontTenSourceState AguaLFrontEightSourceState
 AguaLFrontInductiveNameVectorSearch AguaLFrontInductiveExprVector AguaLFrontInductiveRecStored AguaLFrontInductiveRecLimits
 AguaLFrontInductiveRecCheckCode AguaLFrontInductiveRecChecks AguaLFrontInductiveRecSource AguaLFrontInductiveCtorCheckArithmetic.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Theorem checker_inductive_rec_definition:AguaCheckerSourceFn@REC@=exactViRec.
Proof. vm_compute;reflexivity. Qed.
Theorem checker_inductive_rec_lookup:lookup AguaCheckerSourceProgram "vi_rec"=Some exactViRec.
Proof. rewrite <-checker_inductive_rec_definition;vm_compute;reflexivity. Qed.
Definition recCheckArgs pointer params nTypes nCtors expected nameBase typeBase budget:=
 [pointer;W(Z.of_nat params);W(Z.of_nat nTypes);W(Z.of_nat nCtors);recKWord expected;nameBase;typeBase;budget].
Local Opaque AguaCheckerSourceProgram exec invoke U W add eqb ld64 viRecChecks viRecFinish.
Theorem checker_inductive_rec_source names levels lists graph persistent scratch fuel s pointer record params nCtors expected
 nameBase typeBase budget typeNames types handles nameHandles levelHandles raw returned final:
 TenSourceState names levels lists graph persistent scratch(heap s)handles nameHandles levelHandles raw->
 nameScratchOpen names=false->RecStored(heap s)pointer record->RecLimits record->
 NameVector(heap s)nameBase typeNames->ExprVector levels(heap s)typeBase types->List.length typeNames=List.length types->
 Z.of_nat(List.length typeNames)<wordModulus->Z.of_nat nCtors<wordModulus->Z.of_nat params<1000000000000000000->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"vi_rec"
 (recCheckArgs pointer params(List.length typeNames)nCtors expected nameBase typeBase budget)s=Ok(returned,final)->
 final=s/\returned=[W 0]/\ExportC.validateRec(ExportC.stateLk raw)params(List.length typeNames)nCtors expected typeNames types record=inr tt.
Proof.
 intros State Closed Stored Limits Names Types Length TypesBound CtorsBound ParamsBound Run.
 pose proof State as[[Shared Pool NameBounds LiteralBounds ListBounds Lists Observed Stores Consts Exprs Levels NameIds]Literals].
 pose proof(state_names _ _ _ Shared)as NameStores.
 destruct fuel as[|fuel];[exfalso;exact(invoke_zero_rejected _ _ _ _ _ _ Run)|].
 apply invoke_body with(fd:=exactViRec)in Run;[|exact checker_inductive_rec_lookup].
 destruct Run as[signal[last[Body[Returned Final]]]].
 change(step AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)viRecBody
  (AguaL.State(heap s)(localsInit(recCheckArgs pointer params(List.length typeNames)nCtors expected nameBase typeBase budget)))=Ok(signal,last))in Body.
 set(initial:=AguaL.State(heap s)(localsInit(recCheckArgs pointer params(List.length typeNames)nCtors expected nameBase typeBase budget)))in *.
 unfold viRecBody in Body;cbn[step evalE evalArgs bind initial heap locals localsInit nth recCheckArgs]in Body.
 destruct(ld64(heap s)(tier0 70)pointer)as[idWord|error]eqn:NameRead;cbn[bind]in Body;[|discriminate].
 pose proof(Stored 4%nat ltac:(lia))as[NameCell NameFit];cbn[RecFieldStored recFieldValue recFieldOffset]in NameCell,NameFit;rewrite add_zero in NameCell.
 pose proof(front_id_ld64 _ _ _ _ NameRead)as Id;rewrite NameCell in Id;subst idWord.
 match type of Body with context[invoke ?program ?continuation "name_get" ?args ?state]=>
  destruct(invoke program continuation "name_get" args state)as[[values after]|error]eqn:Getter
 end;cbn[bind]in Body;[|discriminate].
 destruct(checker_inductive_name_get_meaning names levels lists graph persistent scratch fuel initial _ (cvName(recCV record))values after
  handles nameHandles levelHandles raw State(natural_value_word _ NameFit)Getter)
  as[After[handle[rn[Values[Name[Meaning Fit]]]]]];subst after values.
 change(step AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)(viRecChecks viRecFinish)(setLocs initial[8%nat][handle])=Ok(signal,last))in Body.
 set(start:=setLocs initial[8%nat][handle])in *.
 destruct(rec_checks AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)viRecFinish start pointer record params(List.length typeNames)nCtors expected signal last
  Stored eq_refl eq_refl eq_refl eq_refl eq_refl ltac:(unfold wordModulus;lia)TypesBound CtorsBound Body)
  as[Params[Motives[Minors[K Finish]]]].
 destruct(checker_inductive_rec_finish names levels graph fuel start pointer record rn handle params budget nameBase typeBase typeNames types signal last
  NameStores Closed Observed Stored Limits Meaning Names Types Length TypesBound ParamsBound eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl Finish)
  as[Heap[Signal Indices]].
 subst final;rewrite Heap;split;[destruct s;reflexivity|split;[rewrite Signal in Returned;exact Returned|]].
 exact(checked_recursor raw record rn params(List.length typeNames)nCtors expected typeNames types Name Params Motives Minors K Indices).
Qed.
Print Assumptions checker_inductive_rec_source.
'''
def main():
 parser=argparse.ArgumentParser(description=__doc__);parser.add_argument('output',type=Path);args=parser.parse_args()
 source=ROOT/'con-agua-hol-light/artifact/staged/checker.prog'
 if hashlib.sha256(source.read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 _,functions=read_program(source);index=next(i for i,f in enumerate(functions)if f[0]=='vi_rec')
 text=TEXT.replace('@PARTS@',f'AguaCheckerSourcePart{index//32:03d}').replace('@REC@',f'{index:04d}')
 args.output.mkdir(parents=True,exist_ok=True);(args.output/'AguaCheckerFrontInductiveRecCheck.v').write_text(text)
 print('Generated complete actual vi_rec source validator and caller-state preservation.')
if __name__=='__main__':main()
