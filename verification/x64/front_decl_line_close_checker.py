#!/usr/bin/env python3
"""Bind the original enclosing declaration line extractor and prove its actual closing execution."""
import argparse,hashlib
from pathlib import Path
from embed_checker import read_program
from grow_clear_checker import ROOT,SOURCE_SHA
TEXT=r'''
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLFrontInputList AguaLArenaHandleBitOps
 AguaLFrontDeclLineCode AguaLFrontDeclCoreObjectState AguaLFrontDeclMemberNatural
 AguaLFrontSourceObjectMember AguaLFrontSourceMemberModel AguaLFrontSourceMemberLoop AguaLFrontSourceMemberView AguaLFrontSourceMemberBudget AguaLFrontSourceMemberBounds
 AguaCheckerSourceProgram AguaCheckerFrontMember @PART@.
Import ListNotations X64Words AguaL AguaLFrontInputList AguaLArenaHandleBitOps
 AguaLFrontDeclLineCode AguaLFrontDeclCoreObjectState AguaLFrontDeclMemberNatural
 AguaLFrontSourceObjectMember AguaLFrontSourceMemberModel AguaLFrontSourceMemberLoop AguaLFrontSourceMemberView AguaLFrontSourceMemberBudget AguaLFrontSourceMemberBounds.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Theorem checker_decl_line_definition:AguaCheckerSourceFn@INDEX@=exactDeclLine.
Proof. vm_compute;reflexivity. Qed.
Theorem checker_decl_line_lookup:lookup AguaCheckerSourceProgram "rec_decl_line"=Some exactDeclLine.
Proof. rewrite <-checker_decl_line_definition;vm_compute;reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram exec invoke U W word byte eqb.
Theorem checker_decl_line_close_loop fuel m s index closing signal final:
 Z.of_nat(List.length(AguaL.bytes m 243))+4<wordModulus->CoreObjectFrame m index false s->
 memberView(frontInput m)index false=MemberClose closing false->
 exec AguaCheckerSourceProgram fuel declLineLoop s=Ok(signal,final)->
 signal=Returned(declLineCurrent s)/\heap final=m.
Proof.
 intros Size[Heap Cursor Want]View Run;destruct fuel as[|fuel];[discriminate|].
 destruct(member_close_bounds _ _ _ _ _ View)as[Before Inside].
 assert(Length:List.length(frontInput m)=List.length(AguaL.bytes m 243))by(unfold frontInput;apply length_map).
 cbn[exec declLineLoop step evalC evalCmp evalE bind]in Run.
 change(eqb(W 0)(W 0))with true in Run;cbn[bind]in Run.
 unfold declLineIteration in Run;cbn[step evalArgs evalE bind]in Run.
 destruct(invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"next_member"[locals s 0%nat;locals s 1%nat]s)
 as[[members after]|error]eqn:Member;cbn[bind]in Run;[|discriminate].
 destruct(checker_next_member_source fuel s(locals s 0%nat)(locals s 1%nat)members after ltac:(rewrite Heap;lia)Member)
 as[Members After];subst after.
 rewrite Heap,Cursor,Want in Members;rewrite word_constant_value in Members by lia;rewrite Nat2Z.id in Members.
 change(Z.to_nat(U(W(Z.of_nat(wantCode false)))) )with 0%nat in Members.
 change(members=encodeMember(sourceMemberValue(frontInput m)index(wantCode false)))in Members.
 rewrite(member_words(frontInput m)index false),View in Members;subst members.
 cbn[encodeMember viewWords map]in Run;repeat progress(normalize_constants Run).
 injection Run as Signal Final;subst signal final;split;[reflexivity|exact Heap].
Qed.
Print Assumptions checker_decl_line_close_loop.
'''
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 source=ROOT/'con-agua-hol-light/artifact/staged/checker.prog'
 if hashlib.sha256(source.read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 _,functions=read_program(source);index=next(i for i,f in enumerate(functions)if f[0]=='rec_decl_line')
 text=TEXT.replace('@PART@',f'AguaCheckerSourcePart{index//32:03d}').replace('@INDEX@',f'{index:04d}')
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerFrontDeclLineClose.v').write_text(text)
 print('Generated exact enclosing declaration line lookup and closing execution.')
if __name__=='__main__':main()
