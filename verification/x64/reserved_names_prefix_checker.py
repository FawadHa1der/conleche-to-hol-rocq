#!/usr/bin/env python3
"""Expose the two actual name-vector calls at reserved initialization entry."""
import argparse,hashlib
from pathlib import Path
from embed_checker import read_program,Encoder
from grow_clear_checker import ROOT,SOURCE_SHA

def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 source=ROOT/'con-agua-hol-light/artifact/staged/checker.prog'
 if hashlib.sha256(source.read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 data,functions=read_program(source);i,f=next((i,f)for i,f in enumerate(functions)if f[0]=='intern_reserved_pins')
 tail=f[3][2][2][2]
 if f[1:3]!=('0%nat','5%nat')or tail[0]!='seq' or tail[1][0]!='call' or tail[1][2]!='intern_ls':raise ValueError('reserved prefix changed')
 text=f'''From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaCheckerSourceProgram AguaCheckerSourcePart{i//32:03d}.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage.
Open Scope string_scope.
Unset Implicit Arguments.
Definition checkerReservedAfterNames:={Encoder('AguaCheckerSource',data).stmt(tail)}.
Definition checkerReservedNamesBody:=Seq
 (Ite(Compare Ult(Len64 128)(Const(W 71)))(Stop(Const(W 0)))Skip)
 (Seq(Call[0%nat]"rom_names_to"[Const(W 0);Const(W 51);Const(W 1)])
 (Seq(Call[0%nat]"rom_names_to"[Var 0;Const(W 16);Const(W 55)])checkerReservedAfterNames)).
Theorem checker_reserved_names_definition:AguaCheckerSourceFn{i:04d}=FunDecl 0 5 checkerReservedNamesBody.
Proof. vm_compute;reflexivity. Qed.
Theorem checker_reserved_names_lookup:lookup AguaCheckerSourceProgram "intern_reserved_pins"=Some(FunDecl 0 5 checkerReservedNamesBody).
Proof. rewrite<-checker_reserved_names_definition;vm_compute;reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram checkerReservedAfterNames invoke U W len64 setLocs.
Theorem checker_reserved_names_prefix fuel s values final:
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"intern_reserved_pins"[]s=Ok(values,final)->
 exists k firstValues firstAfter secondValues secondAfter signal last,
 fuel=Datatypes.S k/\\
 (U(len64(heap s)(tier0 128))<?U(W 71))%Z=false/\\
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram k)"rom_names_to"[W 0;W 51;W 1]
 (State(heap s)(localsInit[]))=Ok(firstValues,firstAfter)/\\
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram k)"rom_names_to"[hd(W 0)firstValues;W 16;W 55]
 (setLocs firstAfter[0%nat]firstValues)=Ok(secondValues,secondAfter)/\\
 step AguaCheckerSourceProgram(exec AguaCheckerSourceProgram k)checkerReservedAfterNames
 (setLocs secondAfter[0%nat]secondValues)=Ok(signal,last)/\\
 values=retVal signal/\\final=State(heap last)(locals s).
Proof.
 intro Run;apply invoke_body with(fd:=FunDecl 0 5 checkerReservedNamesBody)in Run;[|exact checker_reserved_names_lookup].
 destruct Run as[signal[last[Body[Values Final]]]];destruct fuel as[|k];[discriminate|].
 change(step AguaCheckerSourceProgram(exec AguaCheckerSourceProgram k)checkerReservedNamesBody(State(heap s)(localsInit[]))=Ok(signal,last))in Body.
 cbn[checkerReservedNamesBody step evalC evalE evalCmp evalArgs bind heap]in Body.
 destruct((U(len64(heap s)(tier0 128))<?U(W 71))%Z)eqn:Room;cbn[bind step]in Body;[discriminate|].
 destruct(invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram k)"rom_names_to"[W 0;W 51;W 1]
 (State(heap s)(localsInit[])))as[[firstValues firstAfter]|error]eqn:First;cbn[bind]in Body;[|discriminate].
 change(step AguaCheckerSourceProgram(exec AguaCheckerSourceProgram k)
 (Seq(Call[0%nat]"rom_names_to"[Var 0;Const(W 16);Const(W 55)])checkerReservedAfterNames)
 (setLocs firstAfter[0%nat]firstValues)=Ok(signal,last))in Body.
 cbn[step evalArgs evalE bind]in Body.
 change(locals(setLocs firstAfter[0%nat]firstValues)0)with(hd(W 0)firstValues)in Body.
 destruct(invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram k)"rom_names_to"[hd(W 0)firstValues;W 16;W 55]
 (setLocs firstAfter[0%nat]firstValues))as[[secondValues secondAfter]|error]eqn:Second;cbn[bind]in Body;[|discriminate].
 exists k,firstValues,firstAfter,secondValues,secondAfter,signal,last.
 exact(conj eq_refl(conj eq_refl(conj First(conj Second(conj Body(conj Values Final)))))).
Qed.
Print Assumptions checker_reserved_names_prefix.
'''
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerReservedNamesPrefix.v').write_text(text)
 print('Generated exact two-call original reserved-initialization prefix.')
if __name__=='__main__':main()
