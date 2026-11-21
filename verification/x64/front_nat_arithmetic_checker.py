#!/usr/bin/env python3
"""Bind exact natural-literal arithmetic function bodies to the pinned original source."""
import argparse,hashlib
from pathlib import Path
from embed_checker import read_program
from grow_clear_checker import ROOT,SOURCE_SHA
HEADER=r'''From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLFrontNatLiteralArithmeticCode AguaLFrontDecChunkInvoke AguaLFrontDecChunkValue
 AguaLFrontDecimalReadValue AguaLArenaPool AguaLFrontNatMadModel AguaLFrontNatMadInvoke AguaLFrontNatMadFrame AguaLFrontStringWriteFrame AguaCheckerSourceProgram @PARTS@.
Import ListNotations X64Words AguaL AguaLFrontNatLiteralArithmeticCode AguaLFrontDecChunkInvoke AguaLFrontDecChunkValue AguaLFrontDecimalReadValue AguaLArenaPool AguaLFrontNatMadModel AguaLFrontNatMadInvoke AguaLFrontNatMadFrame AguaLFrontStringWriteFrame.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
'''
TAIL=r'''Local Opaque AguaCheckerSourceProgram exec invoke U W.
Theorem checker_dec_chunk_value fuel s start length first count returned final:
 U start=Z.of_nat first->U length=Z.of_nat count->Z.of_nat(first+count)<wordModulus->(count<=19)%nat->
 (forall j,(first<=j<first+count)%nat->48<=UB(nth j(bytes(heap s)243)(B 0))<=57)->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"dec_chunk"[start;length]s=Ok(returned,final)->
 final=s /\exists value power,returned=[value;power] /\
 U value=decimalValue(bytes(heap s)243)first count /\U power=10^Z.of_nat count.
Proof. apply dec_chunk_value;exact checker_dec_chunk_lookup. Qed.
Theorem checker_nat_mad_execution fuel s offset length multiplier carry returned final:
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"nat_mad"[offset;length;multiplier;carry]s=Ok(returned,final)->
 locals final=locals s /\StringWriteFrame(heap s)(heap final) /\poolTop(heap final)=poolTop(heap s) /\
 exists value,returned=[value] /\natMadModel fuel(heap s)offset length multiplier carry(W 0)(poolTier offset)(poolIndex offset)=Some(value,heap final).
Proof.
 intro Run;destruct(nat_mad_invoke AguaCheckerSourceProgram "nat_mad"fuel s offset length multiplier carry returned final checker_nat_mad_lookup Run)
 as[Locals[value[Values Model]]].
 destruct(nat_mad_model_frame _ _ _ _ _ _ _ _ _ _ _ Model)as[Frame Top].
 exact(conj Locals(conj Frame(conj Top(ex_intro _ value(conj Values Model))))).
Qed.
Print Assumptions checker_nat_mad_execution.
Print Assumptions checker_dec_chunk_definition.
Print Assumptions checker_nat_mad_definition.
Print Assumptions checker_dec_chunk_value.
'''
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args();source=ROOT/'con-agua-hol-light/artifact/staged/checker.prog'
 if hashlib.sha256(source.read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 _,fs=read_program(source);indices={name:next(i for i,f in enumerate(fs)if f[0]==name)for name in ['dec_chunk','nat_mad']}
 text=HEADER.replace('@PARTS@',' '.join(f'AguaCheckerSourcePart{i:03d}'for i in sorted({j//32 for j in indices.values()})))
 for name,i in indices.items():
  body='exactDecChunk'if name=='dec_chunk'else'exactNatMad'
  text+=f'Theorem checker_{name}_definition:AguaCheckerSourceFn{i:04d}={body}.\nProof. vm_compute;reflexivity. Qed.\n'
  text+=f'Theorem checker_{name}_lookup:lookup AguaCheckerSourceProgram "{name}"=Some({body}).\nProof. rewrite <-checker_{name}_definition;vm_compute;reflexivity. Qed.\n'
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerFrontNatArithmetic.v').write_text(text+TAIL)
 print('Generated pinned original dec_chunk/nat_mad identities and complete decimal chunk semantics.')
if __name__=='__main__':main()
