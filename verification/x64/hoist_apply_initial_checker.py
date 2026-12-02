#!/usr/bin/env python3
"""Connect the original four allocations and two zero calls to BucketState."""
import argparse, hashlib
from pathlib import Path
from embed_checker import read_program, Encoder
from grow_clear_checker import ROOT, SOURCE_SHA

def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 source=ROOT/'con-agua-hol-light/artifact/staged/checker.prog'
 if hashlib.sha256(source.read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 data,functions=read_program(source);index=next(i for i,f in enumerate(functions)if f[0]=='hoist_apply')
 after_zero=functions[index][3]
 for _ in range(6):
  if after_zero[0]!='seq':raise ValueError('original allocation/zero prefix changed')
  after_zero=after_zero[2]
 encoder=Encoder('AguaCheckerSource',data)
 text=f'''From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLArenaMemory AguaLAllocationFrame AguaLHoistTargetArray
 AguaLHoistZero AguaLHoistBucketState AguaLHoistApplyInitial AguaLRuntimeSelectedReturn
 AguaCheckerIwAlloc AguaCheckerHoistZero AguaCheckerSourceProgram AguaCheckerSourcePart{index//32:03d}.
Import ListNotations X64Words AguaL AguaLStage AguaLArenaMemory AguaLAllocationFrame AguaLHoistTargetArray
 AguaLHoistZero AguaLHoistBucketState AguaLRuntimeSelectedReturn.
Open Scope string_scope.
Unset Implicit Arguments.
Definition checkerHoistApplyAfterZero:={encoder.stmt(after_zero)}.
Theorem checker_hoist_apply_lookup:lookup AguaCheckerSourceProgram "hoist_apply"=Some AguaCheckerSourceFn{index:04d}.
Proof. vm_compute;reflexivity. Qed.
Theorem checker_hoist_apply_prefix:body AguaCheckerSourceFn{index:04d}=
 Seq(Call[3%nat]"iw_alloc"[Var 1])
 (Seq(Call[4%nat]"iw_alloc"[Var 1])
 (Seq(Call[5%nat]"iw_alloc"[Var 1])
 (Seq(Call[6%nat]"iw_alloc"[Var 1])
 (Seq(Call[7%nat]"hoist_zero"[Var 3;Var 1;Const(W 0)])
 (Seq(Call[7%nat]"hoist_zero"[Var 5;Var 1;Const(W 0)])checkerHoistApplyAfterZero))))).
Proof. vm_compute;reflexivity. Qed.
Definition checkerHoistApplyLocals s order total target heads tails next out:=
 locals s 0%nat=order/\\locals s 1%nat=total/\\locals s 2%nat=target/\\
 locals s 3%nat=heads/\\locals s 4%nat=tails/\\locals s 5%nat=next/\\locals s 6%nat=out.
Local Opaque AguaCheckerSourceProgram exec invoke U W checkerHoistApplyAfterZero.
Theorem checker_hoist_apply_prefix_trace fuel order total target s signal final:
 locals s 0%nat=order->locals s 1%nat=total->locals s 2%nat=target->
 step AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)(body AguaCheckerSourceFn{index:04d})s=Ok(signal,final)->
 exists heads tails next out first second third allocated zeroHead cleared,
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"iw_alloc"[total]s=Ok([heads],first)/\\
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"iw_alloc"[total](setLoc first 3 heads)=Ok([tails],second)/\\
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"iw_alloc"[total](setLoc second 4 tails)=Ok([next],third)/\\
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"iw_alloc"[total](setLoc third 5 next)=Ok([out],allocated)/\\
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"hoist_zero"[heads;total;W 0](setLoc allocated 6 out)=Ok([W 0],zeroHead)/\\
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"hoist_zero"[next;total;W 0](setLoc zeroHead 7(W 0))=Ok([W 0],cleared)/\\
 checkerHoistApplyLocals cleared order total target heads tails next out/\\
 step AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)checkerHoistApplyAfterZero(setLoc cleared 7(W 0))=Ok(signal,final).
Proof.
 intros Order Total Target Run;rewrite checker_hoist_apply_prefix in Run.
'''
 states=['s','(setLoc first 3 heads)','(setLoc second 4 tails)','(setLoc third 5 next)']
 results=['first','second','third','allocated'];bases=['heads','tails','next','out'];calls=['First','Second','Third','Fourth']
 for j,(start,result,base,call)in enumerate(zip(states,results,bases,calls),1):
  previous='Run'if j==1 else f'Tail{j-1}'
  simplify='cbn[evalArgs evalE bind setLoc locals];'
  for k in range(j-1,0,-1):simplify+=f'rewrite Locals{k};cbn[setLoc locals];'
  simplify+='rewrite Total;reflexivity'
  text+=f''' destruct(runtime_call_sequence AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)[{j+2}%nat]"iw_alloc"[Var 1]_
  {start}[total]signal final ltac:({simplify}){previous})as[values{j}[{result}[{call} Tail{j}]]].
 destruct(checker_iw_alloc fuel {start} total values{j} {result} {call})as[{base}[Values{j}[Base{j}[Final{j} Facts{j}]]]];
  subst values{j};cbn[setLocs]in Tail{j}.
 assert(Locals{j}:locals {result}=locals {start})by(rewrite Final{j};reflexivity).
'''
 for j,base,reg,start,result,call in [(5,'heads',3,'(setLoc allocated 6 out)','zeroHead','HeadZero'),(6,'next',5,'(setLoc zeroHead 7(W 0))','cleared','NextZero')]:
  simplify='cbn[evalArgs evalE bind setLoc locals];'
  for k in range(j-1,0,-1):simplify+=f'rewrite Locals{k};cbn[setLoc locals];'
  simplify+='rewrite Total;reflexivity'
  text+=f''' destruct(runtime_call_sequence AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)[7%nat]"hoist_zero"[Var {reg};Var 1;Const(W 0)]_
  {start}[{base};total;W 0]signal final ltac:({simplify})Tail{j-1})as[values{j}[{result}[{call} Tail{j}]]].
 destruct(hoist_zero_execution AguaCheckerSourceProgram fuel "hoist_zero" {base} total(W 0){start}values{j} {result} checker_hoist_zero_lookup {call})
  as[Values{j} Final{j}];subst values{j};cbn[setLocs]in Tail{j}.
 assert(Locals{j}:locals {result}=locals {start})by(rewrite Final{j};reflexivity).
'''
 text+=''' exists heads,tails,next,out,first,second,third,allocated,zeroHead,cleared.
 split;[exact First|split;[exact Second|split;[exact Third|split;[exact Fourth|split;[exact HeadZero|split;[exact NextZero|split;[|exact Tail6]]]]]]].
 unfold checkerHoistApplyLocals.
'''
 for j in range(6,0,-1):text+=f' rewrite Locals{j};cbn[setLoc locals];\n'
 text+=r''' rewrite Order,Total,Target;repeat split;reflexivity.
Qed.
Theorem checker_hoist_apply_initial fuel order total target targets s signal final:
 (U target+U total<=U(frontier(heap s)))%Z->U total=Z.of_nat(List.length targets)->TargetArray(heap s)target targets->
 locals s 0%nat=order->locals s 1%nat=total->locals s 2%nat=target->
 step AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)(body AguaCheckerSourceFn'''+f'{index:04d}'+r''')s=Ok(signal,final)->
 exists heads tails next out cleared,
 BucketState(heap cleared)target heads tails next total targets 0/\
 (U out=U next+U total)%Z/\(U out+U total<wordModulus)%Z/\
 (U out+U total<=Z.of_nat(List.length(words(heap cleared)(tier0 200))))%Z/\
 checkerHoistApplyLocals cleared order total target heads tails next out/\
 step AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)checkerHoistApplyAfterZero(setLoc cleared 7(W 0))=Ok(signal,final).
Proof.
 intros Owned Count Targets Order Total Target Run.
 destruct(checker_hoist_apply_prefix_trace fuel order total target s signal final Order Total Target Run)
  as(heads & tails & next & out & first & second & third & allocated & zeroHead & cleared & First & Second & Third & Fourth & HeadZero & NextZero & Registers & Tail).
 destruct(AguaLHoistApplyInitial.invocation AguaCheckerSourceProgram fuel "iw_alloc" "hoist_zero" s first second third allocated zeroHead cleared
  target total heads tails next out targets checker_iw_alloc_lookup checker_hoist_zero_lookup Owned Count Targets First Second Third Fourth HeadZero NextZero)
  as[Initial[NextOut[Small[Room Frame]]]].
 exists heads,tails,next,out,cleared;exact(conj Initial(conj NextOut(conj Small(conj Room(conj Registers Tail))))).
Qed.
Print Assumptions checker_hoist_apply_prefix_trace.
Print Assumptions checker_hoist_apply_initial.
'''
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerHoistApplyInitial.v').write_text(text)
 print('Generated exact original allocation/zero prefix and initialized bucket state; no compiler invoked.')
if __name__=='__main__':main()
