#!/usr/bin/env python3
"""Derive actual constructor allocation and reachable parameter separation."""
import argparse
from pathlib import Path
TEXT=r'''

From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import Frontend Syntax ScanTypes ExportC X64Words AguaL AguaLArenaMemory AguaLWordStoreFrame AguaLFrontIdGet
 AguaLFrontTenSourceState AguaLFrontUtf8State AguaLFrontSourcePayloadNatural AguaLFrontSourceConstantPayload
 AguaLFrontParamPutRoom AguaLFrontParamPutFrame AguaLFrontParamPutPrefix AguaLFrontParamSlice AguaLFrontParamArrayFrame
 AguaLFrontDeclSourceState AguaLFrontInductiveWorkBlock AguaLFrontInductiveCtorStored
 AguaLFrontInductivePermanentOwnership AguaLFrontInductivePermanentWords AguaLFrontInductivePermanentGeometry
 AguaLFrontInductivePermanentFrame AguaLFrontInductivePermanentExtension AguaLFrontInductivePermanentAppend AguaLFrontInductiveCvInputs
 AguaLFrontInductiveCvMeaning AguaLFrontInductiveCtorTail AguaLFrontInductiveCtorMeaning AguaLFrontInductiveCtorPermanentInputs AguaLFrontInductiveCtorInstallStores AguaLFrontInductiveAllocCode
 AguaLFrontInductiveCtorInstallCode AguaLFrontInductiveCtorInstallCalls
 AguaCheckerSourceProgram AguaCheckerFrontInductiveAllocator AguaCheckerFrontInductivePermanentEntries
 AguaCheckerFrontInductiveCvSource AguaCheckerFrontInductiveCvStorage.
Import ListNotations ScanTypes X64Words AguaL AguaLArenaMemory AguaLWordStoreFrame AguaLFrontIdGet
 AguaLFrontTenSourceState AguaLFrontUtf8State AguaLFrontSourcePayloadNatural AguaLFrontSourceConstantPayload
 AguaLFrontParamPutRoom AguaLFrontParamPutFrame AguaLFrontParamPutPrefix AguaLFrontParamSlice AguaLFrontParamArrayFrame
 AguaLFrontDeclSourceState AguaLFrontInductiveWorkBlock AguaLFrontInductiveCtorStored
 AguaLFrontInductivePermanentOwnership AguaLFrontInductivePermanentWords AguaLFrontInductivePermanentGeometry
 AguaLFrontInductivePermanentFrame AguaLFrontInductivePermanentExtension AguaLFrontInductivePermanentAppend AguaLFrontInductiveCvInputs
 AguaLFrontInductiveCvMeaning AguaLFrontInductiveCtorTail AguaLFrontInductiveCtorMeaning AguaLFrontInductiveCtorPermanentInputs AguaLFrontInductiveCtorInstallStores AguaLFrontInductiveAllocCode
 AguaLFrontInductiveCtorInstallCode AguaLFrontInductiveCtorInstallCalls.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
From ConLeche Require Import AguaLFirstCallAccepted AguaLFrontInductiveInstallAbove AguaCheckerFrontInductiveCvAbove AguaCheckerFrontInductiveCtorInstallAppend.
Import AguaLFrontInductiveInstallAbove.
Local Opaque AguaCheckerSourceProgram exec U W add set64.
Theorem checker_inductive_ctor_allocated_above fuel s t returned final:
 ParamReady(heap s)->invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"ind_ctor"[t]s=Ok(returned,final)->
 exists q,returned=[q]/\U q=U(readWord(heap s)(tier0 68)(W 0))+1/\PermanentCvAbove(heap final)(add q(W 1))(U q).
Proof.
 intros Ready Run.
 destruct fuel as[|fuel];[exfalso;exact(AguaLFirstCallAccepted.invoke_zero_rejected _ _ _ _ _ _ Run)|].
 unfold invoke in Run;rewrite checker_inductive_ctor_append_lookup in Run.
 change((r<-step AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)indCtorBody(AguaL.State(heap s)(localsInit[t]));;
 let '(signal,after):=r in Ok(retVal signal,AguaL.State(heap after)(locals s)))=Ok(returned,final))in Run.
 destruct(step AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)indCtorBody(AguaL.State(heap s)(localsInit[t])))as[[signal last]|error]eqn:Body;cbn[bind]in Run;[|discriminate].
 injection Run as Returned Final.
 destruct(ind_ctor_body_calls _ _ _ _ _ Body)
 as(allocationValues&allocated&n&ps&ty&cvValues&installed&Allocate&TagBound&NameRead&ParamsRead&TypeRead&Cv&Tail).
 destruct fuel as[|fuel];[exfalso;exact(AguaLFirstCallAccepted.invoke_zero_rejected _ _ _ _ _ _ Allocate)|].
 destruct(checker_inductive_alloc_ready(Datatypes.S fuel)(AguaL.State(heap s)(localsInit[t]))(W 7)allocationValues allocated Ready Allocate)
 as[AllocatedLocals[q[AllocatedValues[Base[Header[AllocatedReady[Written[Arrays Prefix]]]]]]]].
 subst allocationValues.
 set(tagged:=indCtorTagged allocated[q])in *.
 assert(TagHeap:heap tagged=set64(heap allocated)(tier0 68)q(W 4))by reflexivity.
 assert(TagBase:locals tagged 1=q)by reflexivity.
 rewrite TagBase in Cv.
 assert(AllocatedOwned:PermanentOwned(heap allocated)q(W 7)).
 { eapply permanent_allocated;[exact AllocatedReady|exact Base|exact Header]. }
 destruct(permanent_field_preserved _ q(W 7)(W 0)(W 4)AllocatedOwned ltac:(change(0<7);lia))as[TagPreserved[TagValue Others]].
 rewrite add_zero in TagPreserved;rewrite <-TagHeap in TagPreserved.
 pose proof(permanent_preserved_owned _ _ _ _ TagPreserved)as TaggedOwned.
 assert(CvOwned:PermanentOwned(heap tagged)(add q(W 1))(W 4)).
 { apply permanent_subblock with(base:=q)(size:=W 7);[exact TaggedOwned|change(1<7);lia|change(1+4<=7);lia]. }
 assert(Lower:U q<=U(readWord(heap tagged)(tier0 68)(W 0))+1).
 { rewrite(permanent_preserved_header _ _ _ _ TagPreserved),Header,Base;change(U(W 7))with 7;lia. }
 destruct(checker_inductive_cv_allocated_above fuel tagged(add q(W 1))n ps ty(U q)cvValues installed CvOwned Lower Cv)
 as[CvValues[CvLocals[Extension Above]]].
 assert(InstalledOwned:PermanentOwned(heap installed)q(W 7)).
 { eapply permanent_owned_growth;[exact TaggedOwned|exact(proj1(permanent_extended_owned _ _ _ _ Extension))|exact(permanent_extended_growth _ _ _ _ Extension)]. }

 destruct(ind_ctor_stores _ _ _ _ _ Tail)as[Signal[Memory LastLocals]].
 subst cvValues;cbn[heap setLocs setLoc hd tl]in Memory.
 cbn[locals setLocs setLoc hd tl Nat.eqb]in Memory,Signal.
 rewrite CvLocals,TagBase in Memory,Signal.
 assert(Same:readWord(heap last)(tier0 68)(add(add q(W 1))(W 1))=readWord(heap installed)(tier0 68)(add(add q(W 1))(W 1))).
 { rewrite add_assoc;change(add(W 1)(W 1))with(W 2);rewrite Memory.
   apply(permanent_words_outside _ _ q(W 7)5 2 InstalledOwned);cbn[indCtorTailWords List.length];change(U(W 7))with 7;lia. }
 assert(LastAbove:PermanentCvAbove(heap last)(add q(W 1))(U q)).
 { intros pool Pointer;rewrite Same in Pointer;exact(Above pool Pointer). }
 subst signal;cbn[retVal]in Returned;subst returned final;cbn[heap].
 exists q;split;[reflexivity|split;[exact Base|exact LastAbove]].
Qed.
Print Assumptions checker_inductive_ctor_allocated_above.
'''
def main():
 parser=argparse.ArgumentParser(description=__doc__);parser.add_argument('output',type=Path);args=parser.parse_args()
 args.output.mkdir(parents=True,exist_ok=True);(args.output/'AguaCheckerFrontInductiveCtorAbove.v').write_text(TEXT)
 print('Generated actual constructor allocation and parameter-footprint separation.')
if __name__=='__main__':main()
