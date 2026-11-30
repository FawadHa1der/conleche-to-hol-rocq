#!/usr/bin/env python3
"""Derive freshness and reachable parameter separation from actual type installation."""
import argparse
from pathlib import Path
TEXT=r'''

From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import Frontend Syntax ScanTypes ExportC X64Words AguaL AguaLArenaMemory AguaLWordStoreFrame AguaLFrontIdGet
 AguaLFrontTenSourceState AguaLFrontUtf8State AguaLFrontSourcePayloadNatural AguaLFrontSourceConstantPayload
 AguaLFrontParamPutRoom AguaLFrontParamPutFrame AguaLFrontParamPutPrefix AguaLFrontParamSlice AguaLFrontParamArrayFrame
 AguaLFrontDeclSourceState AguaLFrontInductiveWorkBlock AguaLFrontInductiveTypeStored
 AguaLFrontInductivePermanentOwnership AguaLFrontInductivePermanentWords AguaLFrontInductivePermanentGeometry
 AguaLFrontInductivePermanentFrame AguaLFrontInductivePermanentExtension AguaLFrontInductivePermanentAppend AguaLFrontInductiveCvInputs
 AguaLFrontInductiveCvMeaning AguaLFrontInductiveTypeTail AguaLFrontInductiveCapsLayout AguaLFrontInductiveAllocCode
 AguaLFrontInductiveTypeInstallCode AguaLFrontInductiveTypeInstallCalls
 AguaCheckerSourceProgram AguaCheckerFrontInductiveAllocator AguaCheckerFrontInductivePermanentEntries
 AguaCheckerFrontInductiveCvSource AguaCheckerFrontInductiveCvStorage.
Import ListNotations ScanTypes X64Words AguaL AguaLArenaMemory AguaLWordStoreFrame AguaLFrontIdGet
 AguaLFrontTenSourceState AguaLFrontUtf8State AguaLFrontSourcePayloadNatural AguaLFrontSourceConstantPayload
 AguaLFrontParamPutRoom AguaLFrontParamPutFrame AguaLFrontParamPutPrefix AguaLFrontParamSlice AguaLFrontParamArrayFrame
 AguaLFrontDeclSourceState AguaLFrontInductiveWorkBlock AguaLFrontInductiveTypeStored
 AguaLFrontInductivePermanentOwnership AguaLFrontInductivePermanentWords AguaLFrontInductivePermanentGeometry
 AguaLFrontInductivePermanentFrame AguaLFrontInductivePermanentExtension AguaLFrontInductivePermanentAppend AguaLFrontInductiveCvInputs
 AguaLFrontInductiveCvMeaning AguaLFrontInductiveTypeTail AguaLFrontInductiveCapsLayout AguaLFrontInductiveAllocCode
 AguaLFrontInductiveTypeInstallCode AguaLFrontInductiveTypeInstallCalls.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.

From ConLeche Require Import AguaLFirstCallAccepted AguaLFrontInductiveInstallAbove AguaCheckerFrontInductiveCvAbove AguaCheckerFrontInductiveTypeInstallAppend.
Import AguaLFrontInductiveInstallAbove.
Local Opaque AguaCheckerSourceProgram exec U W add set64.

Theorem checker_inductive_type_allocated_above fuel s t returned final:
 ParamReady(heap s)->invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"ind_type"[t]s=Ok(returned,final)->
 exists q,returned=[q]/\U q=U(readWord(heap s)(tier0 68)(W 0))+1/\PermanentCvAbove(heap final)(add q(W 1))(U q).
Proof.
 intros Ready Run.
 destruct fuel as[|fuel];[exfalso;exact(AguaLFirstCallAccepted.invoke_zero_rejected _ _ _ _ _ _ Run)|].
 unfold invoke in Run;rewrite checker_inductive_type_append_lookup in Run.
 change((r<-step AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)indTypeBody(AguaL.State(heap s)(localsInit[t]));;
 let '(signal,after):=r in Ok(retVal signal,AguaL.State(heap after)(locals s)))=Ok(returned,final))in Run.
 destruct(step AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)indTypeBody(AguaL.State(heap s)(localsInit[t])))as[[signal last]|error]eqn:Body;cbn[bind]in Run;[|discriminate].
 injection Run as Returned Final.
 destruct(ind_type_body_calls _ _ _ _ _ Body)
 as(allocationValues&allocated&n&ps&ty&cvValues&installed&capsValues&after&Allocate&TagBound&NameRead&ParamsRead&TypeRead&Cv&Caps&Return).
 destruct fuel as[|fuel];[exfalso;exact(AguaLFirstCallAccepted.invoke_zero_rejected _ _ _ _ _ _ Allocate)|].
 destruct(checker_inductive_alloc_ready(Datatypes.S fuel)(AguaL.State(heap s)(localsInit[t]))(W 20)allocationValues allocated Ready Allocate)
 as[AllocatedLocals[q[AllocatedValues[Base[Header[AllocatedReady[Written[Arrays Prefix]]]]]]]].
 subst allocationValues.
 set(tagged:=indTypeTagged allocated[q])in *.
 assert(TagHeap:heap tagged=set64(heap allocated)(tier0 68)q(W 3))by reflexivity.
 assert(TagBase:locals tagged 1=q)by reflexivity.
 rewrite TagBase in Cv.
 assert(AllocatedOwned:PermanentOwned(heap allocated)q(W 20)).
 { eapply permanent_allocated;[exact AllocatedReady|exact Base|exact Header]. }
 destruct(permanent_field_preserved _ q(W 20)(W 0)(W 3)AllocatedOwned ltac:(change(0<20);lia))as[TagPreserved[TagValue Others]].
 rewrite add_zero in TagPreserved;rewrite <-TagHeap in TagPreserved.
 pose proof(permanent_preserved_owned _ _ _ _ TagPreserved)as TaggedOwned.
 assert(CvOwned:PermanentOwned(heap tagged)(add q(W 1))(W 4)).
 { apply permanent_subblock with(base:=q)(size:=W 20);[exact TaggedOwned|change(1<20);lia|change(1+4<=20);lia]. }
 assert(Lower:U q<=U(readWord(heap tagged)(tier0 68)(W 0))+1).
 { rewrite(permanent_preserved_header _ _ _ _ TagPreserved),Header,Base;change(U(W 20))with 20;lia. }
 destruct(checker_inductive_cv_allocated_above fuel tagged(add q(W 1))n ps ty(U q)cvValues installed CvOwned Lower Cv)
 as[CvValues[CvLocals[Extension Above]]].
 assert(InstalledOwned:PermanentOwned(heap installed)q(W 20)).
 { eapply permanent_owned_growth;[exact TaggedOwned|exact(proj1(permanent_extended_owned _ _ _ _ Extension))|exact(permanent_extended_growth _ _ _ _ Extension)]. }
 subst cvValues;cbn[setLocs hd tl setLoc locals Nat.eqb]in Caps.
 rewrite CvLocals,TagBase in Caps.
 assert(CapsOwned:PermanentOwned(heap(setLoc installed 2(W 0)))(add q(W 5))(W 15)).
 { cbn[heap setLoc];apply permanent_subblock with(base:=q)(size:=W 20);[exact InstalledOwned|change(5<20);lia|change(5+15<=20);lia]. }
 destruct(checker_inductive_caps_layout _ _ _ _ _ CapsOwned Caps)as[CapsValues[CapsLocals[CapsPreserved CapsStored]]].
 cbn[heap setLoc]in CapsPreserved.
 assert(Same:readWord(heap after)(tier0 68)(add(add q(W 1))(W 1))=readWord(heap installed)(tier0 68)(add(add q(W 1))(W 1))).
 { rewrite add_assoc;change(add(W 1)(W 1))with(W 2).
   apply(permanent_preserved_outside _ _ _ _ CapsPreserved);left.
   rewrite(proj1(work_block_address _ 68 q(W 20)(W 2)(proj1 InstalledOwned)(proj2 InstalledOwned)ltac:(change(2<20);lia))),
    (proj1(work_block_address _ 68 q(W 20)(W 5)(proj1 InstalledOwned)(proj2 InstalledOwned)ltac:(change(5<20);lia))).
   change(U(W 2))with 2;change(U(W 5))with 5;lia. }
 assert(AfterAbove:PermanentCvAbove(heap after)(add q(W 1))(U q)).
 { intros pool Pointer;rewrite Same in Pointer;exact(Above pool Pointer). }
 subst capsValues;cbn[step evalArgs evalE bind setLocs hd tl setLoc locals Nat.eqb]in Return.
 rewrite CapsLocals in Return;cbn[setLoc locals Nat.eqb]in Return;rewrite CvLocals,TagBase in Return.
 injection Return as Signal Last;subst signal last;cbn[retVal]in Returned;subst returned final;cbn[heap setLocs setLoc].
 exists q;split;[reflexivity|split;[exact Base|exact AfterAbove]].
Qed.
Print Assumptions checker_inductive_type_allocated_above.
'''
def main():
 parser=argparse.ArgumentParser(description=__doc__);parser.add_argument('output',type=Path);args=parser.parse_args()
 args.output.mkdir(parents=True,exist_ok=True);(args.output/'AguaCheckerFrontInductiveTypeAbove.v').write_text(TEXT)
 print('Generated actual type allocation and parameter-footprint separation.')
if __name__=='__main__':main()
