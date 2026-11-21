#!/usr/bin/env python3
"""Check off-domain word-sum arithmetic and its actual parser rejection in the pinned program."""
import argparse, hashlib
from pathlib import Path
from grow_clear_checker import ROOT, SOURCE_SHA

TEXT = r'''From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLArenaMemory.
Open Scope string_scope.
Open Scope Z_scope.
Definition overflowControls:list word:=map W(repeat 0 16++[1]++repeat 0 55++[1]).
Definition overflowWords(a:tiered):list word:=if hi a then [] else
 match arr a with
 |1%nat=>overflowControls
 |16%nat=>[W 0]
 |66%nat=>[W 134217728]
 |70%nat=>map W[10;0;0;0;0;1;18446744073709551615;0;0;0;0]
 |71%nat=>map W[1;0]
 |_=>[] end.
Definition overflowMem:=Mem(fun _=>[])overflowWords(fun _=>W 0).
Definition overflowState:=State overflowMem(localsInit[]).
Definition overflowCtorArgs:=map W[0;0;0;18446744073709551615;1;1;1;1].
Example pinned_vi_ctor_wrap:
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram 8)"vi_ctor"overflowCtorArgs overflowState=Ok([W 1],overflowState).
Proof. vm_compute;reflexivity. Qed.
Print Assumptions pinned_vi_ctor_wrap.

Definition validationOverflowControls:list word:=map W(repeat 0 16++[1]++repeat 0 53++[3;0;1]++repeat 0 120).
Definition validationOverflowRecords:list word:=map W
 [31;0;0;0;1;2;0;0;0;0;0;18446744073709551615;
  1;0;0;0;1;18446744073709551615;0;0;0;0;
  2;0;0;0;1;18446744073709551615;0;0;0;0].
Definition validationOverflowWords(a:tiered):list word:=if hi a then [] else match arr a with
 |1%nat=>validationOverflowControls|16%nat=>[W 0]|64%nat=>[W 4294967296;W 2]|66%nat=>[W 134217728]
 |70%nat=>validationOverflowRecords|71%nat=>map W([2;1;2]++repeat 0 61)|_=>[]end.
Definition validationOverflowState:=State(Mem(fun _=>[])validationOverflowWords(fun _=>W 0))(localsInit[]).
Example pinned_validate_ind_wrap:
 match invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram 80)"validate_ind_d"(map W[1;1;12;2;32;0])validationOverflowState with
 |Ok(returned,final)=>returned=[W 9;W 18446744073709551615]/\
 readWord(heap final)(tier0 71)(W 0)=W 10/\readWord(heap final)(tier0 71)(W 9)=W 12/\readWord(heap final)(tier0 71)(W 10)=W 22
 |Error _=>False end.
Proof. vm_compute;repeat split;reflexivity. Qed.
Print Assumptions pinned_validate_ind_wrap.
Definition parsedOverflowBytes:list byte:=map B[123;34;116;121;112;101;115;34;58;91;123;34;110;97;109;101;34;58;48;44;34;108;101;118;101;108;80;97;114;97;109;115;34;58;91;93;44;34;116;121;112;101;34;58;48;44;34;99;116;111;114;115;34;58;91;49;44;50;93;44;34;105;115;82;101;99;34;58;102;97;108;115;101;44;34;105;115;82;101;102;108;101;120;105;118;101;34;58;102;97;108;115;101;44;34;105;115;85;110;115;97;102;101;34;58;102;97;108;115;101;44;34;110;117;109;73;110;100;105;99;101;115;34;58;48;44;34;110;117;109;78;101;115;116;101;100;34;58;48;44;34;110;117;109;80;97;114;97;109;115;34;58;49;56;52;52;54;55;52;52;48;55;51;55;48;57;53;53;49;54;49;53;125;93;44;34;99;116;111;114;115;34;58;91;123;34;110;97;109;101;34;58;49;44;34;108;101;118;101;108;80;97;114;97;109;115;34;58;91;93;44;34;116;121;112;101;34;58;48;44;34;105;115;85;110;115;97;102;101;34;58;102;97;108;115;101;44;34;110;117;109;70;105;101;108;100;115;34;58;49;44;34;110;117;109;80;97;114;97;109;115;34;58;49;56;52;52;54;55;52;52;48;55;51;55;48;57;53;53;49;54;49;53;125;44;123;34;110;97;109;101;34;58;50;44;34;108;101;118;101;108;80;97;114;97;109;115;34;58;91;93;44;34;116;121;112;101;34;58;48;44;34;105;115;85;110;115;97;102;101;34;58;102;97;108;115;101;44;34;110;117;109;70;105;101;108;100;115;34;58;49;44;34;110;117;109;80;97;114;97;109;115;34;58;49;56;52;52;54;55;52;52;48;55;51;55;48;57;53;53;49;54;49;53;125;93;44;34;114;101;99;115;34;58;91;93;125].
Definition parsedOverflowWords(a:tiered):list word:=if hi a then [] else match arr a with
 |70%nat|71%nat=>repeat(W 0)64|_=>validationOverflowWords a end.
Definition parsedOverflowState:=State(Mem(fun a=>if Nat.eqb a 243 then parsedOverflowBytes else[])parsedOverflowWords(fun _=>W 0))(localsInit[]).
(** The apparent word/Nat discrepancy above is outside the actual
    parser domain: its twenty-digit parameter is rejected before validation. *)
Example pinned_ind_fields_long_rejected:
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram 512)"ind_fields"[W 0]parsedOverflowState=Error(Aborted(W 580)).
Proof. vm_compute;reflexivity. Qed.
Print Assumptions pinned_ind_fields_long_rejected.

'''

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output',type=Path)
    args=parser.parse_args()
    source=ROOT/'con-agua-hol-light/artifact/staged/checker.prog'
    if hashlib.sha256(source.read_bytes()).hexdigest()!=SOURCE_SHA:
        raise ValueError('pinned source changed')
    args.output.mkdir(parents=True,exist_ok=True)
    (args.output/'AguaCheckerFrontInductiveValidationOverflow.v').write_text(TEXT)
    print('Generated concrete original vi_ctor overflow execution against the pinned complete program.')

if __name__=='__main__':main()
