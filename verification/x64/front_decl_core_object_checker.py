#!/usr/bin/env python3
"""Connect the original declaration object iteration with its strict source state."""
import argparse,hashlib
from pathlib import Path
from grow_clear_checker import ROOT,SOURCE_SHA
TEXT=r'''
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL Scan ScanTypes ScanCursorObject ScanCursorResult
 AguaLArenaHandleBitOps AguaLArenaPoolReadback AguaLFrontInputList AguaLFrontKeyOracle
 AguaLFrontDeclCorePayload AguaLFrontDeclCoreFields AguaLFrontDeclCoreObjectState
 AguaLFrontDeclObjectPayloadCode AguaLFrontDeclMemberNatural
 AguaLFrontSourceMemberModel AguaLFrontSourceMemberLoop AguaLFrontSourceMemberView AguaLFrontSourceMemberBudget
 AguaLFrontSourceMemberBounds AguaLFrontSourceObjectPrefix AguaLFrontSourceObjectMember
 AguaCheckerSourceProgram AguaCheckerFrontMember AguaCheckerFrontDeclCoreStep.
Import ListNotations X64Words X64CompilerBin AguaL ScanTypes ScanCursorObject ScanCursorResult
 AguaLArenaHandleBitOps AguaLArenaPoolReadback AguaLFrontInputList AguaLFrontKeyOracle
 AguaLFrontDeclCorePayload AguaLFrontDeclCoreFields AguaLFrontDeclCoreObjectState
 AguaLFrontDeclObjectPayloadCode AguaLFrontDeclMemberNatural
 AguaLFrontSourceMemberModel AguaLFrontSourceMemberLoop AguaLFrontSourceMemberView AguaLFrontSourceMemberBudget
 AguaLFrontSourceMemberBounds AguaLFrontSourceObjectPrefix AguaLFrontSourceObjectMember.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram exec invoke U W word byte eqb.
Theorem checker_decl_object_iteration_core fuel kind m i want seen source result ending s signal final:
 Z.of_nat(List.length(AguaL.bytes m 243))+4<wordModulus->CoreObjectFrame m i want s->
 DeclCorePayload m(ordinaryParamBit kind)seen(localDeclCore s)source->
 successOnly(scanLoop(ordinaryFields kind)(ordinaryRequired kind)(frontInput m)i want seen source)=Some(result,ending)->
 step AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)declObjectPayloadIteration s=Ok(signal,final)->
 heap final=m/\CoreObjectPost kind m result ending signal final.
Proof.
 intros Size Frame Related Source Run;destruct Frame as[Heap Cursor Want].
 assert(Length:List.length(frontInput m)=List.length(AguaL.bytes m 243))by(unfold frontInput;apply length_map).
 pose proof(core_source_inside _ _ _ _ _ _ _ _ _ _ Source)as Inside.
 unfold declObjectPayloadIteration in Run;cbn[step evalArgs evalE bind]in Run.
 destruct(invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"next_member"[locals s 0%nat;locals s 1%nat]s)
 as[[mv ms]|error]eqn:Next;cbn[bind]in Run;[|discriminate].
 destruct fuel as[|fuel].
 { unfold invoke at 1 in Next;rewrite checker_next_member_lookup in Next;cbn[exec bind]in Next;discriminate. }
 destruct(checker_next_member_source(Datatypes.S fuel)s(locals s 0%nat)(locals s 1%nat)mv ms ltac:(rewrite Heap;lia)Next)
 as[Values Same];subst ms.
 rewrite Heap,Cursor,Want in Values;rewrite word_constant_value in Values by lia;rewrite Nat2Z.id in Values.
 replace(Z.to_nat(U(W(Z.of_nat(wantCode want)))))with(wantCode want)in Values by(destruct want;reflexivity).
 rewrite member_words in Values;subst mv.
 rewrite object_member in Source.
 destruct(memberView(frontInput m)i want)as[|position trailing|position key index]eqn:View;
 cbn[finishComplete]in Source;[discriminate| |].
 - destruct(trailing&&negb(Nat.eqb seen 0));[discriminate|].
   destruct(negb(Nat.eqb(Nat.land seen(ordinaryRequired kind))(ordinaryRequired kind)))eqn:Required;[discriminate|].
   apply negb_false_iff,Nat.eqb_eq in Required;injection Source as Result Ending;subst result ending.
   cbn[encodeMember viewWords map]in Run;repeat progress(normalize_constants Run).
   injection Run as Signal Final;subst signal final;split;[exact Heap|].
   cbn[CoreObjectPost hd declCoreSlots nth setLocs setLoc heap locals Nat.eqb].
   split.
   + cbn[evalBin];rewrite add_word_constants;f_equal;lia.
   + exists seen;split;[exact Required|exact Related].
 - destruct(ordinaryFields kind key)as[slot|]eqn:Selected;[|discriminate].
   destruct(negb(Nat.eqb(Nat.land seen(mask slot))0));[discriminate|].
   destruct(read slot(frontInput m)index source)as[next endpoint|tag bad]eqn:Read;[|discriminate].
   destruct(Nat.ltb position endpoint)eqn:Progress;[|discriminate].
   apply Nat.ltb_lt in Progress.
   destruct(member_field_bounds _ _ _ _ _ _ View)as[Position[Index Bound]].
   pose proof(core_source_inside _ _ _ _ _ _ _ _ _ _ Source)as EndpointBound.
   cbn[encodeMember viewWords map]in Run;repeat progress(normalize_constants Run).
   match type of Run with
   |context[invoke ?program ?interpreter "d_member" ?args ?ready]=>
     destruct(invoke program interpreter "d_member"args ready)as[[dv ds]|error]eqn:Child;cbn[bind]in Run;[|discriminate];
     destruct(checker_d_member_ordinary_core fuel kind key slot ready position index endpoint(localDeclCore s)
       (locals s 6%nat)(locals s 7%nat)(locals s 8%nat)dv ds seen source next Selected
       ltac:(cbn[setLoc setLocs heap];try rewrite Heap;exact Size)ltac:(cbn[setLoc setLocs heap];try rewrite Heap;lia)
       ltac:(cbn[setLoc setLocs heap];try rewrite Heap;exact Related)ltac:(cbn[setLoc setLocs heap];try rewrite Heap;exact Read)Child)
     as[Final[Header Payload]];subst ds
   end.
   repeat progress(normalize_constants Run);rewrite Header in Run.
   rewrite !word_constant_value in Run by lia.
   assert(Check:(Z.of_nat endpoint<=?Z.of_nat position)=false)by(apply Z.leb_gt;lia).
   rewrite Check in Run;repeat progress(normalize_constants Run).
   injection Run as Signal Final;subst signal final;split;[exact Heap|].
   cbn[CoreObjectPost];exists endpoint,(Nat.lor seen(mask slot)),next.
   split.
   + constructor;cbn[setLoc setLocs heap locals Nat.eqb];try assumption;try reflexivity.
   + split;[|exact Source].
     cbn[localDeclCore setLoc setLocs heap locals Nat.eqb]in *.
     replace(hd(W 0)(tl dv))with(nth 1 dv(W 0))by(destruct dv as[|a[|b rest]];reflexivity).
     replace(hd(W 0)(tl(tl dv)))with(nth 2 dv(W 0))by(destruct dv as[|a[|b[|c rest]]];reflexivity).
     replace(hd(W 0)(tl(tl(tl dv))))with(nth 3 dv(W 0))by(destruct dv as[|a[|b[|c[|d rest]]]];reflexivity).
     replace(hd(W 0)(tl(tl(tl(tl dv)))))with(nth 4 dv(W 0))by(destruct dv as[|a[|b[|c[|d[|e rest]]]]];reflexivity).
     rewrite Heap in Payload;exact Payload.
Qed.
Print Assumptions checker_decl_object_iteration_core.
'''
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 if hashlib.sha256((ROOT/'con-agua-hol-light/artifact/staged/checker.prog').read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerFrontDeclCoreObject.v').write_text(TEXT)
 print('Generated actual declaration object/source core transition proof.')
if __name__=='__main__':main()
