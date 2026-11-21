#!/usr/bin/env python3
"""Refine original ind_rules allocation and recursive installation to ExportC."""
import argparse,hashlib
from pathlib import Path
from embed_checker import read_program
from grow_clear_checker import ROOT,SOURCE_SHA
TEXT=r'''
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import Frontend Syntax ScanTypes ExportC X64Words AguaL AguaLArenaMemory AguaLWordStoreFrame
 AguaLFrontTenSourceState AguaLFrontUtf8State AguaLFrontParamPutRoom AguaLFrontParamPutPrefix
 AguaLFrontDeclSourceState AguaLFrontInductivePermanentOwnership AguaLFrontInductivePermanentGeometry
 AguaLFrontInductivePermanentFrame AguaLFrontInductivePermanentExtension AguaLFrontInductivePermanentRuleVector
 AguaLFrontInductiveRuleVector AguaLFrontInductiveRuleVectorFrame AguaLFrontInductiveRulesCode
 AguaLFrontInductiveRulesAllocateRun AguaLFrontInductiveRulesGeometry AguaLFrontInductiveRulesFrame AguaLFrontInductiveRulesDecoded
 AguaCheckerSourceProgram @PARTS@ AguaCheckerFrontInductiveAllocator AguaCheckerFrontInductiveRulesLoop.
Import ListNotations ScanTypes X64Words AguaL AguaLArenaMemory AguaLWordStoreFrame
 AguaLFrontTenSourceState AguaLFrontUtf8State AguaLFrontParamPutRoom AguaLFrontParamPutPrefix
 AguaLFrontDeclSourceState AguaLFrontInductivePermanentOwnership AguaLFrontInductivePermanentGeometry
 AguaLFrontInductivePermanentFrame AguaLFrontInductivePermanentExtension AguaLFrontInductivePermanentRuleVector
 AguaLFrontInductiveRuleVector AguaLFrontInductiveRuleVectorFrame AguaLFrontInductiveRulesCode
 AguaLFrontInductiveRulesAllocateRun AguaLFrontInductiveRulesGeometry AguaLFrontInductiveRulesFrame AguaLFrontInductiveRulesDecoded.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Theorem checker_inductive_rules_definition:AguaCheckerSourceFn@RULES@=exactIndRules.
Proof. vm_compute;reflexivity. Qed.
Theorem checker_inductive_rules_lookup:lookup AguaCheckerSourceProgram "ind_rules"=Some exactIndRules.
Proof. rewrite <-checker_inductive_rules_definition;vm_compute;reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram exec U W add mul.
Theorem checker_inductive_rules_install names levels lists graph persistent scratch fuel s source count records handles nameHandles levelHandles raw rich returned final:
 ParamReady(heap s)->TenSourceState names levels lists graph persistent scratch(heap s)handles nameHandles levelHandles raw->Utf8State raw rich->
 RuleVector(heap s)source records->U count=Z.of_nat(List.length records)->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"ind_rules"[source;count]s=Ok(returned,final)->
 exists lo decoded,returned=[lo;count]/\locals final=locals s/\U count<4294967296/\
 U lo=U(readWord(heap s)(tier0 68)(W 0))+1/\
 U(readWord(heap final)(tier0 68)(W 0))=U(readWord(heap s)(tier0 68)(W 0))+11*U count/\
 PermanentExtension(heap s)(heap final)lo(mul(W 11)count)/\
 ParamPrefix(heap s)(heap final)(readWord(heap s)(tier0 68)(W 0))/\
 TenSourceState names levels lists graph persistent scratch(heap final)handles nameHandles levelHandles raw/\
 ExportC.mapM(ExportC.ruleOf(ExportC.stateLk rich))records=inr decoded/\
 List.length decoded=List.length records/\PermanentRuleVector levels(heap final)lo decoded.
Proof.
 intros Ready State Utf8 Vector Length Run.
 destruct fuel as[|fuel];[unfold invoke in Run;rewrite checker_inductive_rules_lookup in Run;discriminate|].
 rewrite(ind_rules_run AguaCheckerSourceProgram fuel s source count checker_inductive_rules_lookup)in Run.
 unfold indRulesRun in Run;destruct(4294967296<=?U count)eqn:Guard;[discriminate|];apply Z.leb_gt in Guard.
 destruct(invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"dind_alloc"[mul(W 11)count]s)as[[allocationValues allocated]|error]eqn:Allocate;cbn[bind]in Run;[|discriminate].
 destruct(checker_inductive_alloc_ready fuel s _ allocationValues allocated Ready Allocate)
 as[AllocatedLocals[lo[AllocatedValues[Base[Header[AllocatedReady[Written[Arrays Prefix]]]]]]]].
 subst allocationValues;cbn[hd]in Run.
 destruct(invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"ind_rules_go"[lo;source;count;W 0]allocated)as[[values last]|error]eqn:Loop;cbn[bind]in Run;[|discriminate].
 injection Run as <- <-.
 assert(Owned:PermanentOwned(heap allocated)lo(mul(W 11)count)).
 { eapply permanent_allocated;[exact AllocatedReady|exact Base|exact Header]. }
 pose proof(permanent_parameter_frame _ _ Written Arrays)as Frame.
 assert(AllocatedState:TenSourceState names levels lists graph persistent scratch(heap allocated)handles nameHandles levelHandles raw).
 { eapply decl_source_state;try exact State;try reflexivity;apply permanent_declaration_frame;exact Frame. }
 assert(AllocatedVector:RuleVector(heap allocated)source records).
 { eapply rule_vector_frame;[exact Frame|simpl;intuition discriminate|exact Vector]. }
 destruct(checker_inductive_rules_go names levels lists graph persistent scratch fuel allocated lo source count(W 0)records handles nameHandles levelHandles raw rich values last
 Guard Length Utf8 Owned AllocatedState AllocatedVector ltac:(change(U(W 0))with 0;exact(proj1(U_range count)))Loop)
 as[Values[LastLocals[Preserved[Below[LastState Results]]]]].
 destruct(rules_vector_of_results rich levels(heap last)lo records ltac:(intros index record Found;apply Results;[change(U(W 0))with 0;lia|exact Found]))as[decoded[Decoded[DecodedLength Meaning]]].
 assert(FinalHeader:U(readWord(heap last)(tier0 68)(W 0))=U(readWord(heap s)(tier0 68)(W 0))+11*U count).
 { rewrite(permanent_preserved_header _ _ _ _ Preserved),Header,rule_count_product by exact Guard;reflexivity. }
 assert(FinalPrefix:ParamPrefix(heap s)(heap last)(readWord(heap s)(tier0 68)(W 0))).
 { intros address Bounds;rewrite Below;[apply Prefix;exact Bounds|change(U(W 0))with 0;rewrite Base;lia]. }
 assert(Extension:PermanentExtension(heap s)(heap last)lo(mul(W 11)count)).
 { constructor;[exact(permanent_preserved_owned _ _ _ _ Preserved)|rewrite FinalHeader;pose proof(U_range count);lia|eapply word_store_trans;[exact Frame|exact(permanent_preserved_frame _ _ _ _ Preserved)]|intros address Bounds Outside;apply FinalPrefix;exact Bounds]. }
 exists lo,decoded;split;[reflexivity|split;[rewrite LastLocals;exact AllocatedLocals|split;[exact Guard|split;[exact Base|split;[exact FinalHeader|split;[exact Extension|split;[exact FinalPrefix|split;[exact LastState|split;[exact Decoded|split;[exact DecodedLength|exact Meaning]]]]]]]]]].
Qed.
Print Assumptions checker_inductive_rules_install.
'''
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 source=ROOT/'con-agua-hol-light/artifact/staged/checker.prog'
 if hashlib.sha256(source.read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 _,functions=read_program(source);index=next(i for i,f in enumerate(functions)if f[0]=='ind_rules')
 text=TEXT.replace('@PARTS@',f'AguaCheckerSourcePart{index//32:03d}').replace('@RULES@',f'{index:04d}')
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerFrontInductiveRulesInstall.v').write_text(text)
 print('Generated complete original ind_rules allocation, ordered rich rules and permanent arena prefix.')
if __name__=='__main__':main()
