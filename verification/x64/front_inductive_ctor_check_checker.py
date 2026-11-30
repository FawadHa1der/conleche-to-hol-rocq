#!/usr/bin/env python3
"""Prove complete original vi_ctor validation against source constructor selection and checks."""
import argparse,hashlib
from pathlib import Path
from grow_clear_checker import ROOT,SOURCE_SHA
TEXT=r'''
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import Syntax Frontend ScanTypes ExportC X64Words X64CompilerBin AguaL AguaLStage
 AguaLArenaNameGraph AguaLArenaNameLevelState AguaLFrontNameMeaning
 AguaLFirstCallAccepted AguaLFrontTenSourceState AguaLFrontEightSourceState AguaLFrontInductiveNameVectorSearch
 AguaLFrontInductiveCtorVector AguaLFrontInductiveCtorStored AguaLFrontInductiveRecordOwnership
 AguaLFrontInductiveCtorLimits AguaLFrontInductiveCtorCheckCode AguaLFrontInductiveCtorCheckArithmetic
 AguaLFrontInductiveCtorIndex AguaLFrontInductiveCtorSource AguaCheckerSourceProgram AguaCheckerFrontInductiveConstructorLookup
 AguaCheckerFrontInductiveCtorFinish AguaCheckerFrontInductiveCtorOwner.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage ScanTypes AguaLArenaNameGraph AguaLArenaNameLevelState
 AguaLFrontNameMeaning AguaLFirstCallAccepted AguaLFrontTenSourceState AguaLFrontEightSourceState
 AguaLFrontInductiveNameVectorSearch AguaLFrontInductiveCtorVector AguaLFrontInductiveCtorStored AguaLFrontInductiveRecordOwnership
 AguaLFrontInductiveCtorLimits AguaLFrontInductiveCtorCheckCode AguaLFrontInductiveCtorCheckArithmetic AguaLFrontInductiveCtorIndex AguaLFrontInductiveCtorSource.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Definition ctorCheckArgs target ordinal owner params budget nameBase count ctorBase:=
 [target;W(Z.of_nat ordinal);owner;W(Z.of_nat params);budget;nameBase;W(Z.of_nat count);ctorBase].
Definition ctorCheckState s args ctorBase index:=
 setLoc(setLocs(AguaL.State(heap s)(localsInit args))[8%nat;9%nat][W 1;W(Z.of_nat index)])10(ctorAddress ctorBase index).
Local Opaque AguaCheckerSourceProgram exec invoke U W add mul eqb viCtorIndex viCtorOwner viCtorFinish.
Theorem checker_inductive_ctor_check names levels lists graph persistent scratch fuel s target name ordinal ownerHandle owner
 params budget nameBase ctorNames ctorBase records handles nameHandles levelHandles raw returned final:
 TenSourceState names levels lists graph persistent scratch(heap s)handles nameHandles levelHandles raw->
 nameScratchOpen names=false->FrontNameMeaning(heap s)target name->FrontNameMeaning(heap s)ownerHandle owner->
 NameVector(heap s)nameBase ctorNames->CtorVector(heap s)ctorBase records->Forall CtorLimits records->
 List.length ctorNames=List.length records->Z.of_nat(List.length ctorNames)<wordModulus->
 Z.of_nat ordinal<wordModulus->Z.of_nat params<1000000000000000000->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"vi_ctor"
 (ctorCheckArgs target ordinal ownerHandle params budget nameBase(List.length ctorNames)ctorBase)s=Ok(returned,final)->
 final=s/\exists index record,returned=[ctorAddress ctorBase index]/\nth_error records index=Some record/\
 ExportC.findLastCtor name ctorNames records=Some record/\
 (match ctorCidx record with None=>True|Some ci=>ci=ordinal end)/\
 (match ctorInduct record with None=>True|Some id=>table_get(st_names raw)id=Some owner end)/\
 exists value,table_get(st_exprs raw)(cvType(ctorCV record))=Some value/\
 (params+ctorNumFields record=ExportC.indPiTeleLen value)%nat.
Proof.
 intros State Closed Target Owner Names Records Limits Length CountBound OrdinalBound ParamsBound Run.
 pose proof State as[[Shared Pool NameBounds LiteralBounds ListBounds Lists Observed Stores Consts Exprs Levels NameIds]Literals].
 pose proof(state_names _ _ _ Shared)as NameStores.
 destruct fuel as[|fuel];[exfalso;exact(invoke_zero_rejected _ _ _ _ _ _ Run)|].
 apply invoke_body with(fd:=exactViCtor)in Run;[|exact checker_inductive_ctor_lookup].
 destruct Run as[signal[last[Body[Returned Final]]]].
 change(step AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)viCtorBody
  (AguaL.State(heap s)(localsInit(ctorCheckArgs target ordinal ownerHandle params budget nameBase(List.length ctorNames)ctorBase)))=Ok(signal,last))in Body.
 unfold viCtorBody in Body;cbn[step evalE evalC evalCmp evalBin evalArgs bind heap locals localsInit nth ctorCheckArgs]in Body.
 destruct(invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"ifl_find_last"
  [nameBase;target;W(Z.of_nat(List.length ctorNames))]
  (AguaL.State(heap s)(localsInit(ctorCheckArgs target ordinal ownerHandle params budget nameBase(List.length ctorNames)ctorBase))))
 as[[values after]|error]eqn:Find;cbn[bind]in Body;[|discriminate].
 destruct(checker_inductive_constructor_lookup names fuel
  (AguaL.State(heap s)(localsInit(ctorCheckArgs target ordinal ownerHandle params budget nameBase(List.length ctorNames)ctorBase)))
  nameBase target name ctorNames ctorBase records values after NameStores Closed Target Names Records Length CountBound Find)
 as[After[[Values Missing]|[index[record[Values[Record[Selected[Owned Stored]]]]]]]].
 - subst after values;cbn[setLocs setLoc heap locals localsInit nth ctorCheckArgs Nat.eqb hd tl]in Body;rewrite X64Words.eqb_refl in Body;discriminate.
 - subst after values;cbn[setLocs setLoc heap locals localsInit nth ctorCheckArgs Nat.eqb hd tl bind]in Body.
   change(eqb(W 1)(W 0))with false in Body;cbn[step evalE evalBin bind setLocs setLoc heap locals localsInit nth ctorCheckArgs Nat.eqb hd tl]in Body.
   rewrite ctor_address_word in Body.
   change(step AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)(Seq viCtorIndex(Seq viCtorOwner viCtorFinish))
    (ctorCheckState s(ctorCheckArgs target ordinal ownerHandle params budget nameBase(List.length ctorNames)ctorBase)ctorBase index)=Ok(signal,last))in Body.
   set(start:=ctorCheckState s(ctorCheckArgs target ordinal ownerHandle params budget nameBase(List.length ctorNames)ctorBase)ctorBase index)in *.
   assert(StartHeap:heap start=heap s)by reflexivity.
   assert(RecordLimits:CtorLimits record).
   { rewrite Forall_forall in Limits;apply Limits;eapply nth_error_In;exact Record. }
   cbn[step]in Body.
   destruct(step AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)viCtorIndex start)as[[indexSignal indexed]|error]eqn:IndexRun;
     cbn[bind]in Body;[|discriminate].
   destruct(ctor_index_check _ _ start(ctorAddress ctorBase index)record ordinal indexSignal indexed Stored eq_refl eq_refl OrdinalBound IndexRun)
     as[IndexSignal[Indexed IndexChecked]];subst indexSignal indexed;cbn[bind]in Body.
   destruct(step AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)viCtorOwner start)as[[ownerSignal owned]|error]eqn:OwnerRun;
     cbn[bind]in Body;[|discriminate].
   destruct(checker_inductive_ctor_owner names levels lists graph persistent scratch fuel start(ctorAddress ctorBase index)record ownerHandle owner
     handles nameHandles levelHandles raw ownerSignal owned State Closed Stored Owner eq_refl eq_refl OwnerRun)
     as[OwnerSignal[OwnerHeap[OwnerFrame OwnerChecked]]];subst ownerSignal;cbn[bind]in Body.
   assert(OwnerState:TenSourceState names levels lists graph persistent scratch(heap owned)handles nameHandles levelHandles raw)by(now rewrite OwnerHeap).
   assert(OwnerStored:CtorStored(heap owned)(ctorAddress ctorBase index)record)by(now rewrite OwnerHeap).
   destruct(checker_inductive_ctor_finish names levels lists graph persistent scratch fuel owned(ctorAddress ctorBase index)record params budget
     handles nameHandles levelHandles raw signal last OwnerState OwnerStored RecordLimits ParamsBound
     ltac:(rewrite OwnerFrame by discriminate;reflexivity)ltac:(rewrite OwnerFrame by discriminate;reflexivity)
     ltac:(rewrite OwnerFrame by discriminate;reflexivity)Body)
     as[LastHeap[Signal Fields]].
   subst final;rewrite LastHeap,OwnerHeap,StartHeap;split;[destruct s;reflexivity|].
   exists index,record;split;[rewrite Signal in Returned;exact Returned|].
   exact(conj Record(conj Selected(conj IndexChecked(conj OwnerChecked Fields)))).
Qed.
Theorem checker_inductive_ctor_source names levels lists graph persistent scratch fuel s target name ordinal ownerHandle owner
 params budget nameBase ctorNames ctorBase records handles nameHandles levelHandles raw returned final:
 TenSourceState names levels lists graph persistent scratch(heap s)handles nameHandles levelHandles raw->
 nameScratchOpen names=false->FrontNameMeaning(heap s)target name->FrontNameMeaning(heap s)ownerHandle owner->
 NameVector(heap s)nameBase ctorNames->CtorVector(heap s)ctorBase records->Forall CtorLimits records->
 List.length ctorNames=List.length records->Z.of_nat(List.length ctorNames)<wordModulus->
 Z.of_nat ordinal<wordModulus->Z.of_nat params<1000000000000000000->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"vi_ctor"
 (ctorCheckArgs target ordinal ownerHandle params budget nameBase(List.length ctorNames)ctorBase)s=Ok(returned,final)->
 final=s/\exists index record,returned=[ctorAddress ctorBase index]/\
 ExportC.orderTypeCtors(ExportC.stateLk raw)params ctorNames records owner[name]ordinal=inr[record].
Proof.
 intros State Closed Target Owner Names Records Limits Length CountBound OrdinalBound ParamsBound Run.
 destruct(checker_inductive_ctor_check names levels lists graph persistent scratch fuel s target name ordinal ownerHandle owner
 params budget nameBase ctorNames ctorBase records handles nameHandles levelHandles raw returned final
 State Closed Target Owner Names Records Limits Length CountBound OrdinalBound ParamsBound Run)
 as[Final[index[record[Returned[Record[Selected[Index[OwnerChecked Fields]]]]]]]].
 split;[exact Final|exists index,record;split;[exact Returned|]].
 eapply checked_constructor_single;[exact Selected|exact Index|exact OwnerChecked|exact Fields].
Qed.
Print Assumptions checker_inductive_ctor_source.
Print Assumptions checker_inductive_ctor_check.
'''
def main():
 parser=argparse.ArgumentParser(description=__doc__);parser.add_argument('output',type=Path);args=parser.parse_args()
 source=ROOT/'con-agua-hol-light/artifact/staged/checker.prog'
 if hashlib.sha256(source.read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 args.output.mkdir(parents=True,exist_ok=True);(args.output/'AguaCheckerFrontInductiveCtorCheck.v').write_text(TEXT)
 print('Generated complete original vi_ctor source selection, optional checks, exact field count, and caller-state preservation.')
if __name__=='__main__':main()
