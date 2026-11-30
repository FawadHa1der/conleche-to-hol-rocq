#!/usr/bin/env python3
"""Prove original vi_recs_go validates every source recursor in record order."""
import argparse,hashlib
from pathlib import Path
from embed_checker import read_program
from grow_clear_checker import ROOT,SOURCE_SHA
TEXT=r'''
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax Frontend ScanTypes ExportC X64Words X64CompilerBin AguaL AguaLStage AguaLFirstCallAccepted
 AguaLArenaNameGraph AguaLFrontTenSourceState AguaLFrontInductiveNameVectorSearch AguaLFrontInductiveExprVector
 AguaLFrontInductiveRecVector AguaLFrontInductiveRecLimits AguaLFrontInductiveRecCheckCode
 AguaLFrontInductiveRecTraversalCode AguaLFrontInductiveRecTraversalSource AguaLInductiveTelescope
 AguaCheckerSourceProgram AguaCheckerFrontInductiveRecCheck @PARTS@.
Import ListNotations ScanTypes X64Words X64CompilerBin AguaL AguaLStage AguaLFirstCallAccepted
 AguaLArenaNameGraph AguaLFrontTenSourceState AguaLFrontInductiveNameVectorSearch AguaLFrontInductiveExprVector
 AguaLFrontInductiveRecVector AguaLFrontInductiveRecLimits AguaLFrontInductiveRecCheckCode
 AguaLFrontInductiveRecTraversalCode AguaLFrontInductiveRecTraversalSource AguaLInductiveTelescope.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Theorem checker_inductive_recs_go_definition:AguaCheckerSourceFn@REC@=exactViRecsGo.
Proof. vm_compute;reflexivity. Qed.
Theorem checker_inductive_recs_go_lookup:lookup AguaCheckerSourceProgram "vi_recs_go"=Some exactViRecsGo.
Proof. rewrite <-checker_inductive_recs_go_definition;vm_compute;reflexivity. Qed.
Definition recsGoArgs recBase count params nTypes nCtors expected nameBase typeBase budget start:=
 [recBase;W(Z.of_nat count);W(Z.of_nat params);W(Z.of_nat nTypes);W(Z.of_nat nCtors);recKWord expected;nameBase;typeBase;budget;W(Z.of_nat start)].
Local Opaque AguaCheckerSourceProgram exec invoke U W add mul eqb.
Theorem checker_inductive_recs_go names levels lists graph persistent scratch fuel:
 forall s recBase records params nCtors expected nameBase typeBase budget start typeNames types handles nameHandles levelHandles raw returned final,
 TenSourceState names levels lists graph persistent scratch(heap s)handles nameHandles levelHandles raw->
 nameScratchOpen names=false->RecVector(heap s)recBase records->Forall RecLimits records->
 NameVector(heap s)nameBase typeNames->ExprVector levels(heap s)typeBase types->List.length typeNames=List.length types->
 Z.of_nat(List.length records)<wordModulus->Z.of_nat start<wordModulus->
 Z.of_nat(List.length typeNames)<wordModulus->Z.of_nat nCtors<wordModulus->Z.of_nat params<1000000000000000000->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"vi_recs_go"
 (recsGoArgs recBase(List.length records)params(List.length typeNames)nCtors expected nameBase typeBase budget start)s=Ok(returned,final)->
 final=s/\returned=[W 0]/\RecordsCheckedFrom start
 (fun record=>ExportC.validateRec(ExportC.stateLk raw)params(List.length typeNames)nCtors expected typeNames types record=inr tt)records.
Proof.
 induction fuel as[|fuel IH];intros s recBase records params nCtors expected nameBase typeBase budget start typeNames types handles nameHandles levelHandles raw returned final
 State Closed Records Limits Names Types Length CountBound StartBound TypesBound CtorsBound ParamsBound Run.
 - exfalso;exact(invoke_zero_rejected _ _ _ _ _ _ Run).
 - apply invoke_body with(fd:=exactViRecsGo)in Run;[|exact checker_inductive_recs_go_lookup].
   destruct Run as[signal[last[Body[Returned Final]]]].
   change(step AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)viRecsGoBody
    (AguaL.State(heap s)(localsInit(recsGoArgs recBase(List.length records)params(List.length typeNames)nCtors expected nameBase typeBase budget start)))=Ok(signal,last))in Body.
   set(initial:=AguaL.State(heap s)(localsInit(recsGoArgs recBase(List.length records)params(List.length typeNames)nCtors expected nameBase typeBase budget start)))in *.
   unfold viRecsGoBody in Body;cbn[step evalC evalCmp evalE evalBin evalArgs bind initial heap locals localsInit nth recsGoArgs]in Body.
   rewrite !U_W,!Z.mod_small in Body by lia.
   destruct(Z.leb(Z.of_nat(List.length records))(Z.of_nat start))eqn:Done;cbn[bind]in Body.
   + apply Z.leb_le in Done;injection Body as Signal Last;subst signal last final;cbn[retVal]in Returned.
     split;[destruct s;reflexivity|split;[exact Returned|]].
     intros index record Index Record;assert((index<List.length records)%nat)by(apply nth_error_Some;rewrite Record;discriminate);lia.
   + apply Z.leb_gt in Done;destruct(nth_error records start)as[record|]eqn:Record;[|apply nth_error_None in Record;lia].
     destruct(Records start record Record)as[Owned Stored].
     assert(Limit:RecLimits record)by(rewrite Forall_forall in Limits;apply Limits;eapply nth_error_In;exact Record).
     cbn[initial heap locals localsInit nth recsGoArgs]in Body;rewrite rec_address_word in Body.
     match type of Body with context[invoke ?program ?continuation "vi_rec" ?args ?state]=>
      destruct(invoke program continuation "vi_rec" args state)as[[values after]|error]eqn:Check
     end;cbn[bind]in Body;[|discriminate].
     destruct(checker_inductive_rec_source names levels lists graph persistent scratch fuel initial(recAddress recBase start)record params nCtors expected
      nameBase typeBase budget typeNames types handles nameHandles levelHandles raw values after
      State Closed Stored Limit Names Types Length TypesBound CtorsBound ParamsBound Check)as[After[Values Current]].
     subst after values;cbn[initial setLocs setLoc heap locals localsInit nth recsGoArgs Nat.eqb hd tl]in Body;rewrite successor_word in Body.
     match type of Body with context[invoke ?program ?continuation "vi_recs_go" ?args ?state]=>
      destruct(invoke program continuation "vi_recs_go" args state)as[[values after]|error]eqn:Call
     end;cbn[bind]in Body;[|discriminate].
     destruct(IH(setLocs initial[10%nat][W 0])recBase records params nCtors expected nameBase typeBase budget(Datatypes.S start)
      typeNames types handles nameHandles levelHandles raw values after State Closed Records Limits Names Types Length CountBound
      ltac:(rewrite Nat2Z.inj_succ;lia)TypesBound CtorsBound ParamsBound Call)as[After[Values Tail]].
     subst after values;cbn[setLocs setLoc heap locals Nat.eqb hd tl]in Body;injection Body as Signal Last;subst signal last final;cbn[retVal]in Returned.
     split;[destruct s;reflexivity|split;[exact Returned|]].
     intros index r Bound R;destruct(Nat.eq_dec index start)as[Same|Other].
     * subst index;rewrite Record in R;injection R as Same;subst r;exact Current.
     * exact(Tail index r ltac:(lia)R).
Qed.
Theorem checker_inductive_recs_go_source names levels lists graph persistent scratch fuel s recBase records params nCtors expected
 nameBase typeBase budget typeNames types handles nameHandles levelHandles raw returned final:
 TenSourceState names levels lists graph persistent scratch(heap s)handles nameHandles levelHandles raw->
 nameScratchOpen names=false->RecVector(heap s)recBase records->Forall RecLimits records->
 NameVector(heap s)nameBase typeNames->ExprVector levels(heap s)typeBase types->List.length typeNames=List.length types->
 Z.of_nat(List.length records)<wordModulus->Z.of_nat(List.length typeNames)<wordModulus->
 Z.of_nat nCtors<wordModulus->Z.of_nat params<1000000000000000000->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"vi_recs_go"
 (recsGoArgs recBase(List.length records)params(List.length typeNames)nCtors expected nameBase typeBase budget 0)s=Ok(returned,final)->
 final=s/\returned=[W 0]/\ExportC.mapM
 (ExportC.validateRec(ExportC.stateLk raw)params(List.length typeNames)nCtors expected typeNames types)records=inr(repeat tt(List.length records)).
Proof.
 intros State Closed Records Limits Names Types Length CountBound TypesBound CtorsBound ParamsBound Run.
 destruct(checker_inductive_recs_go names levels lists graph persistent scratch fuel s recBase records params nCtors expected nameBase typeBase budget 0
  typeNames types handles nameHandles levelHandles raw returned final State Closed Records Limits Names Types Length CountBound
  ltac:(unfold wordModulus;lia)TypesBound CtorsBound ParamsBound Run)as[Final[Returned Checked]].
 split;[exact Final|split;[exact Returned|apply checked_unit_map;apply checked_records_all;exact Checked]].
Qed.
Print Assumptions checker_inductive_recs_go_source.
'''
def main():
 parser=argparse.ArgumentParser(description=__doc__);parser.add_argument('output',type=Path);args=parser.parse_args()
 source=ROOT/'con-agua-hol-light/artifact/staged/checker.prog'
 if hashlib.sha256(source.read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 _,functions=read_program(source);index=next(i for i,f in enumerate(functions)if f[0]=='vi_recs_go')
 text=TEXT.replace('@PARTS@',f'AguaCheckerSourcePart{index//32:03d}').replace('@REC@',f'{index:04d}')
 args.output.mkdir(parents=True,exist_ok=True);(args.output/'AguaCheckerFrontInductiveRecsGo.v').write_text(text)
 print('Generated complete original recursor-array traversal and source map validation.')
if __name__=='__main__':main()
