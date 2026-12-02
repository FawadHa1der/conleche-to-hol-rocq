#!/usr/bin/env python3
"""Retain the actual hoist memo/pin frame through the source front/suffix sequence."""
import argparse,hashlib
from pathlib import Path
from embed_checker import read_program,Encoder
from grow_clear_checker import ROOT,SOURCE_SHA

def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 source=ROOT/'con-agua-hol-light/artifact/staged/checker.prog'
 if hashlib.sha256(source.read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 data,functions=read_program(source);body=next(f[3]for f in functions if f[0]=='prepare_prelude')
 for _ in range(9):
  if body[0]!='seq':raise ValueError('original preparation prefix changed')
  body=body[2]
 text=r'''From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import Syntax SourcePrepareFront SourcePrepareFrontLength X64Words X64CompilerBin AguaL AguaLStage AguaLArenaMemory AguaLArenaNameGraphExtension
 AguaLFrontTenSourceState AguaLFrontFullDeclarationArena AguaLFrontParamPutRoom AguaLFrontLowArrayFrame AguaLFrontLowArrayState
 AguaLPrepRest AguaLPrepRestFrame AguaLPrepFrontWriteMeaning AguaLPrepareCandidateMeaning AguaLPrepareOutput AguaLPrepareOutputJoin
 AguaLAllocationFrame AguaCheckerPrepareFrontFrame AguaLPrepareHoistFrame AguaCheckerPrepareHoistFrame AguaCheckerPrepareFrontRest AguaLRuntimeSelectedReturn AguaCheckerPrepFront AguaCheckerPrepFrontSource AguaCheckerPrepRest AguaCheckerPrepRestSource AguaCheckerPrepareWorkspace AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLStage AguaLArenaMemory AguaLArenaNameGraphExtension AguaLFrontTenSourceState AguaLFrontFullDeclarationArena AguaLFrontParamPutRoom
 AguaLFrontLowArrayFrame AguaLFrontLowArrayState AguaLPrepRest AguaLPrepRestFrame AguaLPrepFrontWriteMeaning AguaLPrepareCandidateMeaning AguaLPrepareOutput AguaLRuntimeSelectedReturn AguaLAllocationFrame.
Open Scope string_scope.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram exec invoke U W prepRestResult checkerPrepareAfterRest.
Theorem checker_prepare_front_rest_retained names levels lists graph persistent scratch handles nameHandles levelHandles raw
 (prefix suffix:list Declaration) fuel s pre out used signal final:
 TenSourceState names levels lists graph persistent scratch(heap s)handles nameHandles levelHandles raw->
 ParamReady(heap s)->FullDeclarationArena levels(heap s)(prefix++suffix)->readWord(heap s)(tier0 1)(W 1)=W 0->
 U pre=Z.of_nat(List.length prefix)->PreparationWorkspace(heap s)out used(fullDeclarationCount(heap s))->
 (forall index,U index<U(fullDeclarationCount(heap s))->readWord(heap s)(tier0 200)(add used index)=W 0)->
 locals s 0%nat=pre->locals s 1%nat=fullDeclarationCount(heap s)->locals s 2%nat=out->locals s 3%nat=used->
 step AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)checkerPrepareAfterZero s=Ok(signal,final)->
 exists names' output remaining after emitted,
 SourcePrepareFront.front prefix suffix=(output,remaining)/\U emitted=Z.of_nat(List.length(output++remaining))/\
 PreparationOutput(heap after)out(W 0)(prefix++suffix)(output++remaining)/\
 NameViewsExtend names names'/\TenSourceState names' levels lists graph persistent scratch(heap after)handles nameHandles levelHandles raw/\
 ParamReady(heap after)/\FullDeclarationArena levels(heap after)(prefix++suffix)/\readWord(heap after)(tier0 1)(W 1)=W 0/\
 locals after=locals(setLoc s 4(W 0))/\AguaLPrepareHoistFrame.Frame(heap s)(heap after)/\frontier(heap after)=frontier(heap s)/\
 step AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)checkerPrepareAfterRest(setLoc after 5 emitted)=Ok(signal,final).
Proof.
 intros Before Params Arena Flag Pre Geometry Zero LocalPre LocalCount LocalOut LocalUsed Run.
 rewrite checker_prepare_front_rest_definition in Run.
 destruct(runtime_call_sequence AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)[4%nat]"prep_front"
 [Var 0;Var 1;Var 2;Var 3;Const(W 0)]_ s[pre;fullDeclarationCount(heap s);out;used;W 0]signal final
 ltac:(cbn[evalArgs evalE bind];rewrite LocalPre,LocalCount,LocalOut,LocalUsed;reflexivity)Run)
 as(frontValues & middle & FrontCall & RestRun).
 destruct(checker_prep_front_source names levels lists graph persistent scratch handles nameHandles levelHandles raw prefix suffix
 fuel s pre out used frontValues middle Before Params Arena Flag Pre Geometry Zero FrontCall)
 as[FrontValues[MiddleLocals[names'[output[remaining[Views[MiddleState[MiddleParams[MiddleArena[MiddleFlag[Front[Remain Output]]]]]]]]]]]].
 subst frontValues;cbn[setLocs]in RestRun.
 destruct(runtime_call_sequence AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)[5%nat]"prep_rest"
 [Var 1;Var 2;Var 3;Var 0;Var 0]_(setLoc middle 4(W 0))[fullDeclarationCount(heap s);out;used;pre;pre]signal final
 ltac:(cbn[evalArgs evalE bind setLoc locals];rewrite MiddleLocals,LocalCount,LocalOut,LocalUsed,LocalPre;reflexivity)RestRun)
 as(restValues & after & RestCall & Tail).
 destruct(checker_prep_front fuel pre(fullDeclarationCount(heap s))out used(W 0)s[W 0]middle FrontCall)as[_[_ Trace]].
 pose proof(checker_prep_front_trace_geometry pre(fullDeclarationCount(heap s))out used(W 0)(heap s)(heap middle)Trace Geometry)as MiddleGeometry.
 destruct(checker_prep_rest_source prefix suffix(prefix++suffix)fuel(setLoc middle 4(W 0))(fullDeclarationCount(heap s))out used pre pre restValues after
 eq_refl Pre(proj1 Arena)MiddleGeometry ltac:(lia)RestCall)as[emitted[RestValues[AfterLocals[Count[RemainAfter RestOutput]]]]].
 cbn[heap setLoc]in Count,RestOutput;rewrite Remain in Count,RestOutput.
 subst restValues;cbn[setLocs]in Tail.
 assert(Length:List.length output=List.length prefix).
 { pose proof(SourcePrepareFrontLength.length_front prefix suffix)as H;rewrite Front in H;exact H. }
 assert(Steps:Z.to_nat(U(fullDeclarationCount(heap s))-U pre)=List.length suffix).
 { rewrite(proj1 Arena),app_length,Nat2Z.inj_add,Pre;replace(Z.of_nat(List.length prefix)+Z.of_nat(List.length suffix)-Z.of_nat(List.length prefix))with(Z.of_nat(List.length suffix))by lia;apply Nat2Z.id. }
 destruct(prep_rest_execution AguaCheckerSourceProgram fuel "prep_rest"(fullDeclarationCount(heap s))out used pre pre(setLoc middle 4(W 0))[emitted]after checker_prep_rest_lookup RestCall)as[_ After].
 rewrite Steps in After;cbn[heap setLoc]in After.
 assert(Low:LowArrayFrame(heap middle)(heap after))by(rewrite After;cbn[heap];apply prep_rest_low_arrays).
 assert(Joined:PreparationOutput(heap after)out(W 0)(prefix++suffix)(output++remaining)).
 { apply AguaLPrepareOutputJoin.append_output.
   - rewrite After;cbn[heap];apply(AguaLPrepareOutputJoin.rest_prefix(List.length suffix)(heap middle)out used pre pre(prefix++suffix)output(W 0));try exact Output;try lia.
     + destruct Geometry as[Separate[Small Room]];rewrite(proj1 Arena),app_length,Nat2Z.inj_add in Separate,Small;rewrite Pre;pose proof(U_range(fullDeclarationCount(heap s)));lia.
     + rewrite U_W;change(0+Z.of_nat(List.length output)<=U pre);rewrite Length,Pre;lia.
   - rewrite(AguaLPrepareOutputJoin.advance_zero(List.length output)pre ltac:(rewrite Length;exact Pre));exact RestOutput. }
 assert(HoistFrame:AguaLPrepareHoistFrame.Frame(heap s)(heap after)).
 { pose proof(checker_prepare_hoist_frame "prep_front" fuel[pre;fullDeclarationCount(heap s);out;used;W 0]s[W 0]middle
     checker_prepare_hoist_prep_front_member FrontCall)as FrontFrame.
   pose proof(checker_prepare_hoist_frame "prep_rest" fuel[fullDeclarationCount(heap s);out;used;pre;pre](setLoc middle 4(W 0))[emitted]after
     checker_prepare_hoist_prep_rest_member RestCall)as RestFrame.
   cbn[heap setLoc]in RestFrame;exact(AguaLPrepareHoistFrame.trans _ _ _ FrontFrame RestFrame). }
 assert(Frontier:frontier(heap after)=frontier(heap s)).
 { destruct(checker_prepare_front_frame "prep_front" fuel[pre;fullDeclarationCount(heap s);out;used;W 0]s[W 0]middle
     checker_prepare_front_prep_front_member FrontCall)as[_[_[_[Keep _]]]].
   unfold frontier;rewrite(low_array_control _ _ Low);exact Keep. }
 exists names',output,remaining,after,emitted;split;[exact Front|split].
 - rewrite Count,app_length,Nat2Z.inj_add,Length,Pre;reflexivity.
 - split;[exact Joined|split;[exact Views|split]].
   + exact(low_array_source names' levels lists graph persistent scratch(heap middle)(heap after)handles nameHandles levelHandles raw MiddleState Low).
   + split;[exact(low_array_parameters _ _ Low MiddleParams)|split].
     * exact(low_array_declarations names' levels lists graph persistent scratch(heap middle)(heap after)handles nameHandles levelHandles raw(prefix++suffix)MiddleState Low MiddleParams MiddleArena).
     * split;[rewrite(low_array_control _ _ Low);exact MiddleFlag|split;[rewrite AfterLocals;cbn[setLoc locals];rewrite MiddleLocals;reflexivity|split;[exact HoistFrame|split;[exact Frontier|exact Tail]]]].
Qed.
Print Assumptions checker_prepare_front_rest_retained.
'''.replace('BODY',Encoder('AguaCheckerSource',data).stmt(body))
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerPrepareFrontRestRetained.v').write_text(text)
 print('Generated retained hoist memo/pin frame through actual front/suffix calls; not compiled.')
if __name__=='__main__':main()
