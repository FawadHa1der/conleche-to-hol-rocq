#!/usr/bin/env python3
"""Prove the exact original apply_ind parse/validate/install call chain."""
import argparse,hashlib
from pathlib import Path
from embed_checker import read_program
from grow_clear_checker import ROOT,SOURCE_SHA
TEXT=r'''
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import Syntax Frontend ScanTypes ExportC X64Words AguaL AguaLStage AguaLFirstCallAccepted AguaLArenaMemory
 AguaLArenaNameGraph AguaLWordStoreFrame AguaLRuntimeSelectedReturn AguaLFrontInputList ScanCursorResult ScanCursorIndDecl
 AguaLFrontTenSourceState AguaLFrontUtf8State AguaLFrontInductiveUtf8Validation AguaLFrontInductiveWorkCode
 AguaLFrontInductiveScratchState AguaLFrontInductiveBlockReadback AguaLFrontInductiveBlockAllLimits
 AguaLFrontInductiveTypeCheckSource AguaLFrontInductiveOrderResult AguaLFrontInductiveInstallState AguaLFrontInductiveApplyCode AguaLFrontInductiveApplyFrame
 AguaLFrontParamPutRoom AguaLFrontParamPutPrefix AguaLFrontInductiveRowMeaning AguaLFrontDeclPushGeometry
 AguaCheckerSourceProgram @PARTS@ AguaCheckerFrontInductiveFieldsReady AguaCheckerFrontInductiveValidation AguaCheckerFrontInductiveValidationFrame AguaCheckerFrontInductiveInstallCompleteLive.
Import ListNotations ScanTypes X64Words AguaL AguaLStage AguaLFirstCallAccepted AguaLArenaMemory AguaLArenaNameGraph AguaLWordStoreFrame AguaLRuntimeSelectedReturn
 AguaLFrontInputList ScanCursorResult AguaLFrontTenSourceState AguaLFrontUtf8State AguaLFrontInductiveUtf8Validation AguaLFrontInductiveWorkCode
 AguaLFrontInductiveScratchState AguaLFrontInductiveBlockReadback AguaLFrontInductiveBlockAllLimits
 AguaLFrontInductiveTypeCheckSource AguaLFrontInductiveOrderResult AguaLFrontInductiveInstallState AguaLFrontInductiveApplyCode AguaLFrontInductiveApplyFrame
 AguaLFrontParamPutRoom AguaLFrontParamPutPrefix AguaLFrontInductiveRowMeaning AguaLFrontDeclPushGeometry.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Theorem checker_apply_ind_live_definition:AguaCheckerSourceFn@INDEX@=exactApplyInd.
Proof. vm_compute;reflexivity. Qed.
Theorem checker_apply_ind_live_lookup:lookup AguaCheckerSourceProgram "apply_ind"=Some exactApplyInd.
Proof. rewrite <-checker_apply_ind_live_definition;vm_compute;reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram exec invoke U W add.
From ConLeche Require Import AguaLFrontInductiveLiveRow.
Import AguaLFrontInductiveLiveRow.
Theorem checker_inductive_apply_live names levels lists graph persistent scratch fuel s start types ctors recs ending returned final handles nameHandles levelHandles raw rich:
 ParamReady(heap s)->TenSourceState names levels lists graph persistent scratch(heap s)handles nameHandles levelHandles raw->
 nameScratchOpen names=false->Utf8State raw rich->
 Z.of_nat(List.length(AguaL.bytes(heap s)243))<wordModulus->WorkSmall(heap s)70->WorkSmall(heap s)71->
 ScanCursorIndDecl.scanIndDecl(frontInput(heap s))start=Success(DRInd types ctors recs)ending->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"apply_ind"[W(Z.of_nat start)]s=Ok(returned,final)->
 returned=[W 0]/\locals final=locals s/\ParamReady(heap final)/\
 TenSourceState names levels lists graph persistent scratch(heap final)handles nameHandles levelHandles raw/\
 U(readWord(heap s)(tier0 68)(W 0))<=U(readWord(heap final)(tier0 68)(W 0))/\
 ParamPrefix(heap s)(heap final)(readWord(heap s)(tier0 68)(W 0))/\
 exists infos row lower,ExportC.declOf(ExportC.stateLk rich)(DRInd types ctors recs)=inr(DeclInd infos(firstTypeParams types))/\
 List.length infos=(List.length types+List.length ctors+List.length recs)%nat/\
 ld64(heap s)(tier0 67)(W 0)=Ok row/\U row<1152921504606846976/\readWord(heap final)(tier0 67)(W 0)=add row(W 1)/\
 LivePermanentIndRow levels(heap final)row lower infos(firstTypeParams types)/\
 (forall old field,U old<U row->0<=field<8->readWord(heap final)(tier0 67)(declField old field)=readWord(heap s)(tier0 67)(declField old field)).
Proof.
 intros Ready State Closed Utf8 Size Small70 Small71 Parsed Run.
 pose proof(@invoke_locals _ _ _ _ _ _ _ Run)as Locals.
 destruct fuel as[|fuel];[exfalso;exact(invoke_zero_rejected _ _ _ _ _ _ Run)|].
 apply invoke_body with(fd:=exactApplyInd)in Run;[|exact checker_apply_ind_live_lookup].
 destruct Run as[signal[last[Body[Returned Final]]]].
 rewrite exec_unroll in Body;change(body exactApplyInd)with applyIndBody in Body.
 set(initial:=AguaL.State(heap s)(localsInit[W(Z.of_nat start)]))in *.
 destruct(runtime_call_sequence AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)[1%nat;2%nat;3%nat;4%nat;5%nat;6%nat]"ind_fields"[Var 0]applyIndValidate initial[W(Z.of_nat start)]signal last eq_refl Body)
 as[fieldValues[parsed[FieldsCall ValidateTail]]].
 destruct(checker_inductive_fields_ready fuel initial start fieldValues parsed types ctors recs ending Size Small70 Small71 Parsed FieldsCall)
 as[ParsedLocals[Arguments[Limits[Ready70[Ready71 FieldsFrame]]]]].
 destruct Arguments as(typeBase&ctorBase&recBase&FieldValues&Types&Ctors&Recs&TypeBound&CtorBound&RecBound);subst fieldValues.
 destruct Limits as[CtorLimits[RecLimits TypeLimits]].
 assert(ParsedState:TenSourceState names levels lists graph persistent scratch(heap parsed)handles nameHandles levelHandles raw).
 { eapply inductive_scratch_source_state;try exact State;try reflexivity;exact FieldsFrame. }
 set(validateStart:=setLocs parsed[1%nat;2%nat;3%nat;4%nat;5%nat;6%nat]
 [typeBase;W(Z.of_nat(List.length types));ctorBase;W(Z.of_nat(List.length ctors));recBase;W(Z.of_nat(List.length recs))])in *.
 assert(ValidateArgs:evalArgs[Var 1;Var 2;Var 3;Var 4;Var 5;Var 6]validateStart=
 Ok[typeBase;W(Z.of_nat(List.length types));ctorBase;W(Z.of_nat(List.length ctors));recBase;W(Z.of_nat(List.length recs))])by reflexivity.
 destruct(runtime_call_sequence AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)[7%nat;8%nat]"validate_ind_d"[Var 1;Var 2;Var 3;Var 4;Var 5;Var 6]applyIndInstall validateStart
 [typeBase;W(Z.of_nat(List.length types));ctorBase;W(Z.of_nat(List.length ctors));recBase;W(Z.of_nat(List.length recs))]signal last ValidateArgs ValidateTail)
 as[validationValues[validated[ValidationCall InstallTail]]].
 destruct(checker_inductive_validation names levels lists graph persistent scratch fuel validateStart typeBase types ctorBase ctors recBase recs handles nameHandles levelHandles raw validationValues validated
 ParsedState Closed Ready71 Types Ctors Recs TypeLimits CtorLimits RecLimits TypeBound CtorBound RecBound ValidationCall)
 as[ValidatedLocals[ValidatedState[FinalTypes[FinalCtors[FinalRecs(output&ordered&pointers&ValidationValues&Validation&OrderPointers&OrderPrefix&OrderLength)]]]]].
 pose proof(checker_inductive_validation_frame "validate_ind_d" fuel _ validateStart validationValues validated checker_inductive_validation_root_member ValidationCall)as ValidationFrame.
 assert(PrefixFrame:ApplyPrefixFrame(heap s)(heap validated)).
 { eapply apply_prefix_frame;[exact FieldsFrame|exact ValidationFrame]. }
 pose proof(apply_prefix_permanent _ _ PrefixFrame)as PermanentArray.
 pose proof(apply_prefix_declarations _ _ PrefixFrame)as DeclarationArray.
 assert(InstallReady:ParamReady(heap validated))by(eapply apply_prefix_ready;[exact PrefixFrame|exact Ready]).
 assert(InstallInputs:InstallationInputs names levels lists graph persistent scratch handles nameHandles levelHandles raw typeBase types ctorBase ctors output pointers recBase recs(heap validated)).
 { constructor;try assumption;rewrite(word_store_bytes _ _ _ PrefixFrame);exact Size. }
 subst validationValues;set(installStart:=setLocs validated[7%nat;8%nat][output;W(Z.of_nat(firstTypeParams types))])in *.
 assert(InstallArgs:evalArgs[Var 1;Var 2;Var 7;Var 4;Var 5;Var 6;Var 8]installStart=
 Ok[typeBase;W(Z.of_nat(List.length types));output;W(Z.of_nat(List.length ctors));recBase;W(Z.of_nat(List.length recs));W(Z.of_nat(firstTypeParams types))]).
 { unfold installStart;cbn[evalArgs evalE bind setLocs setLoc heap locals Nat.eqb hd tl];rewrite ValidatedLocals;reflexivity. }
 destruct(runtime_call_sequence AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)[9%nat]"install_ind_d"[Var 1;Var 2;Var 7;Var 4;Var 5;Var 6;Var 8](Return[Const(W 0)])installStart
 [typeBase;W(Z.of_nat(List.length types));output;W(Z.of_nat(List.length ctors));recBase;W(Z.of_nat(List.length recs));W(Z.of_nat(firstTypeParams types))]signal last InstallArgs InstallTail)
 as[installValues[installed[InstallCall Return]]].
 assert(TypeCount:U(W(Z.of_nat(List.length types)))=Z.of_nat(List.length types))by(rewrite U_W,Z.mod_small;[reflexivity|lia]).
 assert(CtorCount:U(W(Z.of_nat(List.length ctors)))=Z.of_nat(List.length ordered))by(rewrite OrderLength,U_W,Z.mod_small;[reflexivity|lia]).
 assert(RecCount:U(W(Z.of_nat(List.length recs)))=Z.of_nat(List.length recs))by(rewrite U_W,Z.mod_small;[reflexivity|lia]).
 pose proof(first_parameters_limit types TypeLimits)as ParamsSmall.
 assert(Params:U(W(Z.of_nat(firstTypeParams types)))=Z.of_nat(firstTypeParams types)).
 { rewrite U_W,Z.mod_small;[reflexivity|unfold wordModulus;lia]. }
 destruct(checker_inductive_install_complete_live names levels lists graph persistent scratch fuel installStart typeBase(W(Z.of_nat(List.length types)))types ctorBase ctors output(W(Z.of_nat(List.length ctors)))pointers ordered recBase(W(Z.of_nat(List.length recs)))recs(W(Z.of_nat(firstTypeParams types)))(firstTypeParams types)installValues installed handles nameHandles levelHandles raw rich
 InstallReady InstallInputs Utf8 OrderPointers RecLimits TypeCount CtorCount RecCount Params InstallCall)
 as[InstalledValues[InstalledLocals[InstalledReady[InstalledState[Growth[Prefix(infos&row&lower&Source&Length&Row&Small&RowHeader&Meaning&Old)]]]]]].
 assert(SourceDeclaration:ExportC.declOf(ExportC.stateLk rich)(DRInd types ctors recs)=inr(DeclInd infos(firstTypeParams types))).
 { cbn[ExportC.declOf];rewrite <- (utf8_validation raw rich Utf8),Validation;cbn[ExportC.bind fst snd];exact Source. }
 assert(OldHeader:readWord(heap installStart)(tier0 68)(W 0)=readWord(heap s)(tier0 68)(W 0)).
 { unfold readWord;change(heap installStart)with(heap validated);rewrite PermanentArray;reflexivity. }
 rewrite OldHeader in Growth,Prefix.
 assert(OldPermanent:ParamPrefix(heap s)(heap installed)(readWord(heap s)(tier0 68)(W 0))).
 { intros location Bound;rewrite(Prefix location Bound);unfold readWord;change(heap installStart)with(heap validated);rewrite PermanentArray;reflexivity. }
 assert(RowBefore:ld64(heap s)(tier0 67)(W 0)=Ok row).
 { change(ld64(heap validated)(tier0 67)(W 0)=Ok row)in Row;unfold ld64 in Row|-*;rewrite DeclarationArray in Row;exact Row. }
 assert(OldBefore:forall old field,U old<U row->0<=field<8->readWord(heap installed)(tier0 67)(declField old field)=readWord(heap s)(tier0 67)(declField old field)).
 { intros old field Older Field;rewrite(Old old field Older Field);unfold readWord;change(heap installStart)with(heap validated);rewrite DeclarationArray;reflexivity. }
 cbn[step evalArgs evalE bind]in Return;injection Return as Signal Last;subst signal last final;cbn[retVal heap setLocs setLoc]in Returned|-*.
 split;[exact Returned|split;[exact Locals|split;[exact InstalledReady|split;[exact InstalledState|split;[exact Growth|split;[exact OldPermanent|]]]]]].
 exists infos,row,lower;split;[exact SourceDeclaration|split;[rewrite OrderLength in Length;exact Length|split;[exact RowBefore|split;[exact Small|split;[exact RowHeader|split;[exact Meaning|exact OldBefore]]]]]].
Qed.
Print Assumptions checker_inductive_apply_live.
'''
def main():
 parser=argparse.ArgumentParser(description=__doc__);parser.add_argument('output',type=Path);args=parser.parse_args()
 source=ROOT/'con-agua-hol-light/artifact/staged/checker.prog'
 if hashlib.sha256(source.read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 _,functions=read_program(source);index=next(i for i,f in enumerate(functions)if f[0]=='apply_ind')
 text=TEXT.replace('@PARTS@',f'AguaCheckerSourcePart{index//32:03d}').replace('@INDEX@',f'{index:04d}')
 args.output.mkdir(parents=True,exist_ok=True);(args.output/'AguaCheckerFrontInductiveApplyLive.v').write_text(text)
 print('Generated original complete apply_ind parse/validate/install source composition.')
if __name__=='__main__':main()
