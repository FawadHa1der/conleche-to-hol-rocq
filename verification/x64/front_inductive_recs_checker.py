#!/usr/bin/env python3
"""Prove original vi_recs matches the source nested-type bypass and recursor validation map."""
import argparse,hashlib
from pathlib import Path
from embed_checker import read_program
from grow_clear_checker import ROOT,SOURCE_SHA
TEXT=r'''
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import Syntax Frontend ScanTypes ExportC X64Words X64CompilerBin AguaL AguaLStage AguaLFirstCallAccepted
 AguaLArenaNameGraph AguaLFrontTenSourceState AguaLFrontInductiveNameVectorSearch AguaLFrontInductiveExprVector
 AguaLFrontInductiveTypeVector AguaLFrontInductiveRecVector AguaLFrontInductiveRecLimits AguaLFrontInductiveRecCheckCode
 AguaLFrontInductiveRecTraversalCode AguaLFrontInductiveNestedSource AguaCheckerSourceProgram
 AguaCheckerInductiveNested AguaCheckerFrontInductiveRecsGo @PARTS@.
Import ListNotations ScanTypes X64Words X64CompilerBin AguaL AguaLStage AguaLFirstCallAccepted
 AguaLArenaNameGraph AguaLFrontTenSourceState AguaLFrontInductiveNameVectorSearch AguaLFrontInductiveExprVector
 AguaLFrontInductiveTypeVector AguaLFrontInductiveRecVector AguaLFrontInductiveRecLimits AguaLFrontInductiveRecCheckCode
 AguaLFrontInductiveRecTraversalCode AguaLFrontInductiveNestedSource.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Theorem checker_inductive_recs_definition:AguaCheckerSourceFn@REC@=exactViRecs.
Proof. vm_compute;reflexivity. Qed.
Theorem checker_inductive_recs_lookup:lookup AguaCheckerSourceProgram "vi_recs"=Some exactViRecs.
Proof. rewrite <-checker_inductive_recs_definition;vm_compute;reflexivity. Qed.
Definition recsArgs typeBase nTypes recBase nRecs params nCtors expected nameBase exprBase budget:=
 [typeBase;W(Z.of_nat nTypes);recBase;W(Z.of_nat nRecs);W(Z.of_nat params);W(Z.of_nat nCtors);recKWord expected;nameBase;exprBase;budget].
Local Opaque AguaCheckerSourceProgram exec invoke U W add eqb.
Theorem checker_inductive_recs_source names levels lists graph persistent scratch fuel s typeBase typeRecords recBase records params nCtors expected
 nameBase exprBase budget typeNames types handles nameHandles levelHandles raw returned final:
 TenSourceState names levels lists graph persistent scratch(heap s)handles nameHandles levelHandles raw->
 nameScratchOpen names=false->TypeVector(heap s)typeBase typeRecords->RecVector(heap s)recBase records->Forall RecLimits records->
 NameVector(heap s)nameBase typeNames->ExprVector levels(heap s)exprBase types->List.length typeNames=List.length types->
 List.length typeNames=List.length typeRecords->Z.of_nat(List.length records)<wordModulus->
 Z.of_nat(List.length typeRecords)<wordModulus->Z.of_nat nCtors<wordModulus->Z.of_nat params<1000000000000000000->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"vi_recs"
 (recsArgs typeBase(List.length typeRecords)recBase(List.length records)params nCtors expected nameBase exprBase budget)s=Ok(returned,final)->
 final=s/\returned=[W 0]/\
 let selected:=if existsb nestedType typeRecords then []else records in
 ExportC.mapM(ExportC.validateRec(ExportC.stateLk raw)params(List.length typeRecords)nCtors expected typeNames types)selected=inr(repeat tt(List.length selected)).
Proof.
 intros State Closed TypeRecords Records Limits Names Types Length NamesLength CountBound TypesBound CtorsBound ParamsBound Run.
 destruct fuel as[|fuel];[exfalso;exact(invoke_zero_rejected _ _ _ _ _ _ Run)|].
 apply invoke_body with(fd:=exactViRecs)in Run;[|exact checker_inductive_recs_lookup].
 destruct Run as[signal[last[Body[Returned Final]]]].
 change(step AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)viRecsBody
  (AguaL.State(heap s)(localsInit(recsArgs typeBase(List.length typeRecords)recBase(List.length records)params nCtors expected nameBase exprBase budget)))=Ok(signal,last))in Body.
 set(initial:=AguaL.State(heap s)(localsInit(recsArgs typeBase(List.length typeRecords)recBase(List.length records)params nCtors expected nameBase exprBase budget)))in *.
 unfold viRecsBody in Body;cbn[step evalC evalCmp evalE evalBin evalArgs bind initial heap locals localsInit nth recsArgs]in Body.
 match type of Body with context[invoke ?program ?continuation "vi_nested" ?args ?state]=>
  destruct(invoke program continuation "vi_nested" args state)as[[values after]|error]eqn:Scan
 end;cbn[bind]in Body;[|discriminate].
 destruct(checker_inductive_nested fuel initial typeBase typeRecords 0 values after TypeRecords TypesBound ltac:(unfold wordModulus;lia)Scan)
  as[After Values];subst after values;unfold nestedFrom in Body;cbn[skipn]in Body.
 destruct(existsb nestedType typeRecords)eqn:Nested;cbn[setLocs setLoc heap locals localsInit nth recsArgs Nat.eqb hd tl]in Body.
 - change(eqb(W 1)(W 0))with false in Body;cbn[negb bind]in Body.
   injection Body as Signal Last;subst signal last final;cbn[retVal]in Returned;split;[destruct s;reflexivity|split;[exact Returned|reflexivity]].
 - rewrite X64Words.eqb_refl in Body;cbn[negb bind]in Body.
   cbn[initial setLocs setLoc heap locals localsInit nth recsArgs Nat.eqb hd tl]in Body;rewrite <-NamesLength in Body.
   match type of Body with context[invoke ?program ?continuation "vi_recs_go" ?args ?state]=>
    destruct(invoke program continuation "vi_recs_go" args state)as[[values after]|error]eqn:Call
   end;cbn[bind]in Body;[|discriminate].
   match type of Call with invoke _ _ _ _ ?caller=Ok _=>
    destruct(checker_inductive_recs_go_source names levels lists graph persistent scratch fuel caller recBase records params nCtors expected
     nameBase exprBase budget typeNames types handles nameHandles levelHandles raw values after
     State Closed Records Limits Names Types Length CountBound ltac:(now rewrite NamesLength)CtorsBound ParamsBound Call)
     as[After[Values Checked]]
   end;subst after values.
   cbn[setLocs setLoc heap locals Nat.eqb hd tl]in Body;injection Body as Signal Last;subst signal last final;cbn[retVal]in Returned.
   split;[destruct s;reflexivity|split;[exact Returned|now rewrite <-NamesLength]].
Qed.
Print Assumptions checker_inductive_recs_source.
'''
def main():
 parser=argparse.ArgumentParser(description=__doc__);parser.add_argument('output',type=Path);args=parser.parse_args()
 source=ROOT/'con-agua-hol-light/artifact/staged/checker.prog'
 if hashlib.sha256(source.read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 _,functions=read_program(source);index=next(i for i,f in enumerate(functions)if f[0]=='vi_recs')
 text=TEXT.replace('@PARTS@',f'AguaCheckerSourcePart{index//32:03d}').replace('@REC@',f'{index:04d}')
 args.output.mkdir(parents=True,exist_ok=True);(args.output/'AguaCheckerFrontInductiveRecs.v').write_text(text)
 print('Generated complete recursor validation map with original nested-type bypass.')
if __name__=='__main__':main()
