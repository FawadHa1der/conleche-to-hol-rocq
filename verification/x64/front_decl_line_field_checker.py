#!/usr/bin/env python3
"""Prove the complete original declaration line loop from its source-derived field and closing views."""
import argparse,hashlib
from pathlib import Path
from grow_clear_checker import ROOT,SOURCE_SHA
TEXT=r'''
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLFrontInputList AguaLArenaHandleBitOps
 AguaLFrontDeclLineCode AguaLFrontDeclLineSlots AguaLFrontDeclCoreObjectState AguaLFrontDeclMemberNatural
 AguaLFrontDeclCoreFields AguaLFrontDeclCoreSource AguaLFrontDeclRoutingPayload AguaLFrontDeclMetadataSource
 AguaLFrontSourceObjectMember AguaLFrontSourceMemberModel AguaLFrontSourceMemberLoop AguaLFrontSourceMemberView AguaLFrontSourceMemberBudget AguaLFrontSourceMemberBounds
 ScanTypes ScanCursorResult AguaCheckerSourceProgram AguaCheckerFrontMember AguaCheckerFrontDeclRouting AguaCheckerFrontDeclLineClose.
Import ListNotations X64Words AguaL AguaLFrontInputList AguaLArenaHandleBitOps
 AguaLFrontDeclLineCode AguaLFrontDeclLineSlots AguaLFrontDeclCoreObjectState AguaLFrontDeclMemberNatural
 AguaLFrontDeclCoreFields AguaLFrontDeclCoreSource AguaLFrontDeclRoutingPayload AguaLFrontDeclMetadataSource
 AguaLFrontSourceObjectMember AguaLFrontSourceMemberModel AguaLFrontSourceMemberLoop AguaLFrontSourceMemberView AguaLFrontSourceMemberBudget AguaLFrontSourceMemberBounds
 ScanTypes ScanCursorResult.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram exec invoke U W word byte eqb.
Theorem checker_decl_line_field_loop fuel kind m s start position index endpoint closing record signal final:
 Z.of_nat(List.length(AguaL.bytes m 243))+4<wordModulus->CoreObjectFrame m start true s->
 memberView(frontInput m)start true=MemberField position(ordinaryKey kind)index->
 ordinaryReader kind(frontInput m)index=Success record endpoint->(position<endpoint)%nat->
 memberView(frontInput m)endpoint false=MemberClose closing false->
 exec AguaCheckerSourceProgram fuel declLineLoop s=Ok(signal,final)->
 heap final=m/\exists values,signal=Returned values/\hd(W 0)values=ordinaryTag kind/\DeclarationPayload m values record.
Proof.
 intros Size[Heap Cursor Want]View Source Progress Close Run;destruct fuel as[|fuel];[discriminate|].
 destruct(member_field_bounds _ _ _ _ _ _ View)as[Start[Position Index]].
 destruct(member_close_bounds _ _ _ _ _ Close)as[Last Inside].
 assert(Length:List.length(frontInput m)=List.length(AguaL.bytes m 243))by(unfold frontInput;apply length_map).
 cbn[exec declLineLoop step evalC evalCmp evalE bind]in Run.
 change(eqb(W 0)(W 0))with true in Run;cbn[bind]in Run.
 unfold declLineIteration in Run;cbn[step evalArgs evalE bind]in Run.
 destruct(invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"next_member"[locals s 0%nat;locals s 1%nat]s)
 as[[members after]|error]eqn:Member;cbn[bind]in Run;[|discriminate].
 destruct(checker_next_member_source fuel s(locals s 0%nat)(locals s 1%nat)members after ltac:(rewrite Heap;lia)Member)
 as[Members After];subst after.
 rewrite Heap,Cursor,Want in Members;rewrite word_constant_value in Members by lia;rewrite Nat2Z.id in Members.
 change(Z.to_nat(U(W(Z.of_nat(wantCode true)))))with 1%nat in Members.
 change(members=encodeMember(sourceMemberValue(frontInput m)start(wantCode true)))in Members.
 rewrite(member_words(frontInput m)start true),View in Members;subst members.
 cbn[encodeMember viewWords map]in Run;repeat progress(normalize_constants Run).
 match type of Run with
 |context[invoke ?program(exec ?program ?remaining)"decl_val" ?args ?ready]=>
  destruct(invoke program(exec program remaining)"decl_val"args ready)as[[values after]|error]eqn:Value;
  cbn[bind]in Run;[|discriminate];
  destruct(checker_decl_value_source remaining kind ready(W(Z.of_nat position))index record endpoint
   (locals s 2%nat)(locals s 3%nat)(locals s 4%nat)(locals s 5%nat)(locals s 6%nat)
   (locals s 7%nat)(locals s 8%nat)(locals s 9%nat)values after
   ltac:(cbn[heap setLoc setLocs];rewrite Heap;exact Size)
   ltac:(cbn[heap setLoc setLocs];rewrite Heap;exact Source)Value)as[After[Header[Tag[Count Payload]]]];subst after
 end.
 repeat progress(normalize_constants Run);rewrite Header in Run.
 rewrite !word_constant_value in Run by lia.
 assert(Check:(Z.of_nat endpoint<=?Z.of_nat position)=false)by(apply Z.leb_gt;lia).
 rewrite Check in Run;repeat progress(normalize_constants Run).
 fold declLineIteration declLineLoop in Run.
 match type of Run with
 |exec ?program ?remaining declLineLoop ?ready=Ok _=>
  assert(Frame:CoreObjectFrame m endpoint false ready)
   by(constructor;cbn[setLoc setLocs heap locals Nat.eqb];assumption||reflexivity);
  assert(Current:declLineCurrent ready=tl values)
   by(rewrite <-Header;apply decl_line_value_current;exact Count);
  destruct(checker_decl_line_close_loop remaining m ready endpoint closing signal final Size Frame Close Run)as[Signal Final]
 end.
 rewrite Current in Signal;split;[exact Final|exists(tl values);split;[exact Signal|split]].
 - replace(hd(W 0)(tl values))with(nth 1 values(W 0))by(destruct values as[|a[|b rest]];reflexivity);exact Tag.
 - cbn[heap setLoc setLocs]in Payload;rewrite Heap in Payload;exact Payload.
Qed.
Print Assumptions checker_decl_line_field_loop.
'''
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 if hashlib.sha256((ROOT/'con-agua-hol-light/artifact/staged/checker.prog').read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerFrontDeclLineField.v').write_text(TEXT)
 print('Generated complete original declaration field and closing loop proof.')
if __name__=='__main__':main()
