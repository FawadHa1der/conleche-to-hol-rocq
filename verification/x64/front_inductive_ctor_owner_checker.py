#!/usr/bin/env python3
"""Prove original optional constructor-owner checks use the decoded source name."""
import argparse,hashlib
from pathlib import Path
from grow_clear_checker import ROOT,SOURCE_SHA
TEXT=r'''
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import Syntax Frontend ScanTypes X64Words X64CompilerBin AguaL AguaLArenaMemory
 AguaLArenaNameGraph AguaLArenaNameLevelState AguaLFrontIdGet AguaLFrontNameMeaning AguaLFrontPersistentNameEquality
 AguaLFrontSourcePayloadNatural AguaLFrontTenSourceState AguaLFrontEightSourceState AguaLFrontInductiveCtorStored
 AguaLFrontInductiveCtorCheckCode AguaLFrontInductiveCtorCheckArithmetic AguaCheckerSourceProgram AguaCheckerFrontInductiveGetterMeaning.
Import ListNotations X64Words X64CompilerBin AguaL AguaLArenaMemory ScanTypes AguaLArenaNameGraph AguaLArenaNameLevelState
 AguaLFrontIdGet AguaLFrontNameMeaning AguaLFrontPersistentNameEquality AguaLFrontSourcePayloadNatural
 AguaLFrontTenSourceState AguaLFrontEightSourceState AguaLFrontInductiveCtorStored AguaLFrontInductiveCtorCheckCode AguaLFrontInductiveCtorCheckArithmetic.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram exec invoke U W add eqb ld64.
Theorem checker_inductive_ctor_owner names levels lists graph persistent scratch fuel s pointer record ownerHandle owner
 handles nameHandles levelHandles raw signal final:
 TenSourceState names levels lists graph persistent scratch(heap s)handles nameHandles levelHandles raw->
 nameScratchOpen names=false->CtorStored(heap s)pointer record->FrontNameMeaning(heap s)ownerHandle owner->
 locals s 10=pointer->locals s 2=ownerHandle->
 step AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)viCtorOwner s=Ok(signal,final)->
 signal=Normal/\heap final=heap s/\(forall j,j<>11%nat->locals final j=locals s j)/\
 match ctorInduct record with None=>True|Some id=>table_get(st_names raw)id=Some owner end.
Proof.
 intros State Closed Stored Owner Pointer OwnerWord Run.
 pose proof State as[[Shared Pool NameBounds LiteralBounds ListBounds Lists Observed Stores Consts Exprs Levels Names]Literals].
 pose proof(state_names _ _ _ Shared)as NameStores.
 pose proof(Stored 1%nat ltac:(lia))as Field;cbn[CtorFieldStored ctorFieldValue ctorFieldOffset]in Field.
 unfold viCtorOwner in Run;cbn[step evalC evalE evalCmp evalBin evalArgs bind]in Run;rewrite Pointer in Run.
 destruct(ld64(heap s)(tier0 70)(add pointer(W 8)))as[flag|error]eqn:FlagRead;cbn[bind]in Run;[|discriminate].
 pose proof(front_id_ld64 _ _ _ _ FlagRead)as Flag.
 destruct(ctorInduct record)as[id|]eqn:Present.
 - destruct Field as[FlagValue[Value IdBound]].
   change(readWord(heap s)(tier0 70)(add pointer(W 8))=W 1)in FlagValue.
   change(readWord(heap s)(tier0 70)(add pointer(W 9))=W(Z.of_nat id))in Value.
   rewrite FlagValue in Flag;subst flag;change(eqb(W 1)(W 0))with false in Run;cbn[bind]in Run.
   destruct(ld64(heap s)(tier0 70)(add pointer(W 9)))as[actual|error]eqn:ValueRead;cbn[bind]in Run;[|discriminate].
   pose proof(front_id_ld64 _ _ _ _ ValueRead)as Actual;rewrite Value in Actual;subst actual.
   destruct(invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"name_get"[W(Z.of_nat id)]s)
     as[[values after]|error]eqn:Getter;cbn[bind]in Run;[|discriminate].
   destruct(checker_inductive_name_get_meaning names levels lists graph persistent scratch fuel s _ id values after
     handles nameHandles levelHandles raw State(natural_value_word id IdBound)Getter)
     as[After[handle[name[Values[Lookup[Meaning Fit]]]]]].
   subst after values;cbn[setLocs setLoc locals heap Nat.eqb hd tl]in Run;rewrite OwnerWord in Run.
   destruct(eqb handle ownerHandle)eqn:Equal;cbn[bind]in Run;[|discriminate].
   pose proof(comparison names(heap s)handle ownerHandle name owner NameStores Closed Meaning Owner)as Compare.
   rewrite Equal in Compare;symmetry in Compare;apply Syntax.Name_eqb_eq in Compare;subst name.
   injection Run as Signal Final;subst signal final;split;[reflexivity|split;[reflexivity|split;[|exact Lookup]]].
   intros j Other;cbn[setLocs setLoc locals hd tl];assert((j=?11)%nat=false)by(apply Nat.eqb_neq;exact Other);now rewrite H.
 - change(readWord(heap s)(tier0 70)(add pointer(W 8))=W 0)in Field.
   rewrite Field in Flag;subst flag;rewrite X64Words.eqb_refl in Run;cbn[bind]in Run.
   injection Run as Signal Final;subst signal final;repeat split;auto.
Qed.
Print Assumptions checker_inductive_ctor_owner.
'''
def main():
 parser=argparse.ArgumentParser(description=__doc__);parser.add_argument('output',type=Path);args=parser.parse_args()
 source=ROOT/'con-agua-hol-light/artifact/staged/checker.prog'
 if hashlib.sha256(source.read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 args.output.mkdir(parents=True,exist_ok=True);(args.output/'AguaCheckerFrontInductiveCtorOwner.v').write_text(TEXT)
 print('Generated actual optional constructor-owner validation with source name equality.')
if __name__=='__main__':main()
