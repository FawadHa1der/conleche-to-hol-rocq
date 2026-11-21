#!/usr/bin/env python3
"""Refine original parse_rule_d into the full eleven-word rich source rule."""
import argparse,hashlib
from pathlib import Path
from embed_checker import read_program
from grow_clear_checker import ROOT,SOURCE_SHA
TEXT=r'''
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import Frontend Syntax ScanTypes ExportC X64Words AguaL AguaLArenaMemory AguaLFrontIdGet
 AguaLFrontTenSourceState AguaLFrontUtf8State AguaLFrontSourcePayloadNatural AguaLFrontNameMeaning AguaLFrontDeclRowMeaning
 AguaLFrontDeclMeaningFrame AguaLFrontDeclSourceState AguaLFrontRichRule AguaLFrontInductiveRuleSeen AguaLFrontInductiveCvInputs
 AguaLFrontInductivePermanentOwnership AguaLFrontInductivePermanentWords AguaLFrontInductivePermanentFrame
 AguaLFrontInductivePermanentRule AguaLFrontInductiveRuleInstallCode AguaLFrontInductiveRuleInstallCalls AguaLFrontInductiveRuleInstallStores
 AguaCheckerSourceProgram @PARTS@ AguaCheckerFrontInductiveGetterMeaning.
Import ListNotations ScanTypes X64Words AguaL AguaLArenaMemory AguaLFrontIdGet
 AguaLFrontTenSourceState AguaLFrontUtf8State AguaLFrontSourcePayloadNatural AguaLFrontNameMeaning AguaLFrontDeclRowMeaning
 AguaLFrontDeclMeaningFrame AguaLFrontDeclSourceState AguaLFrontRichRule AguaLFrontInductiveRuleSeen AguaLFrontInductiveCvInputs
 AguaLFrontInductivePermanentOwnership AguaLFrontInductivePermanentWords AguaLFrontInductivePermanentFrame
 AguaLFrontInductivePermanentRule AguaLFrontInductiveRuleInstallCode AguaLFrontInductiveRuleInstallCalls AguaLFrontInductiveRuleInstallStores.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Theorem checker_inductive_rule_install_definition:AguaCheckerSourceFn@RULE@=exactIndRule.
Proof. vm_compute;reflexivity. Qed.
Theorem checker_inductive_rule_install_lookup:lookup AguaCheckerSourceProgram "parse_rule_d"=Some exactIndRule.
Proof. rewrite <-checker_inductive_rule_install_definition;vm_compute;reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram exec U W add set64.
Theorem checker_inductive_rule_install names levels lists graph persistent scratch fuel s q rp record returned final handles nameHandles levelHandles raw rich:
 PermanentOwned(heap s)q(W 11)->
 TenSourceState names levels lists graph persistent scratch(heap s)handles nameHandles levelHandles raw->Utf8State raw rich->RuleStored(heap s)rp record->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"parse_rule_d"[q;rp]s=Ok(returned,final)->
 returned=[W 0]/\locals final=locals s/\PermanentPreserved(heap s)(heap final)q(W 11)/\
 TenSourceState names levels lists graph persistent scratch(heap final)handles nameHandles levelHandles raw/\
 exists decoded,ExportC.ruleOf(ExportC.stateLk rich)record=inr decoded/\PermanentRuleMeaning levels(heap final)q decoded.
Proof.
 intros Owned State Utf8 Stored Run.
 destruct fuel as[|fuel];[unfold invoke in Run;rewrite checker_inductive_rule_install_lookup in Run;discriminate|].
 unfold invoke in Run;rewrite checker_inductive_rule_install_lookup in Run.
 change((r<-step AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)indRuleBody(AguaL.State(heap s)(localsInit[q;rp]));;
 let '(signal,after):=r in Ok(retVal signal,AguaL.State(heap after)(locals s)))=Ok(returned,final))in Run.
 destruct(step AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)indRuleBody(AguaL.State(heap s)(localsInit[q;rp])))as[[signal last]|error]eqn:Body;cbn[bind]in Run;[|discriminate].
 injection Run as Returned Final.
 destruct(ind_rule_body_calls _ _ _ _ _ Body)as(n&nameValues&named&ty&exprValues&typed&NameRead&NameCall&TypeRead&TypeCall&Stores).
 pose proof(front_id_ld64 _ _ _ _ NameRead)as NameWord;cbn[heap locals localsInit nth]in NameWord.
 destruct(Stored 0%nat ltac:(lia))as[RawName NameBound];change(readWord(heap s)(tier0 71)(add rp(W 0))=W(Z.of_nat(ruleCtor record)))in RawName.
 rewrite add_zero,NameWord in RawName;subst n;rewrite RawName in NameCall.
 destruct(checker_inductive_name_get_meaning names levels lists graph persistent scratch fuel(AguaL.State(heap s)(localsInit[q;rp]))
 _ (ruleCtor record)nameValues named handles nameHandles levelHandles raw State(natural_word_value _ NameBound)NameCall)
 as[Named[nh[name[NameValues[NameLookup[NameMeaning NameFits]]]]]].
 subst named nameValues;cbn[heap locals setLocs setLoc localsInit nth Nat.eqb hd tl]in TypeRead.
 pose proof(front_id_ld64 _ _ _ _ TypeRead)as TypeWord.
 destruct(Stored 2%nat ltac:(lia))as[RawType TypeBound];change(readWord(heap s)(tier0 71)(add rp(W 2))=W(Z.of_nat(ruleRhs record)))in RawType.
 rewrite TypeWord in RawType;subst ty;rewrite RawType in TypeCall.
 destruct(checker_inductive_expr_get_meaning names levels lists graph persistent scratch fuel
 (setLocs(AguaL.State(heap s)(localsInit[q;rp]))[2%nat][nh])_ (ruleRhs record)exprValues typed handles nameHandles levelHandles raw
 State(natural_word_value _ TypeBound)TypeCall)as[Typed[eh[rhs[ExprValues[TypeLookup[TypeMeaning ExprFits]]]]]].
 subst typed exprValues.
 destruct(ind_rule_stores _ _ _ _ _ Stores)as[Signal Memory].
 cbn[heap locals setLocs setLoc localsInit nth Nat.eqb hd tl]in Memory.
 destruct(Stored 1%nat ltac:(lia))as[RawFields FieldsBound];change(readWord(heap s)(tier0 71)(add rp(W 1))=W(Z.of_nat(ruleNfields record)))in RawFields.
 rewrite RawFields in Memory.
 rewrite Signal in Returned;cbn[retVal]in Returned;subst returned.
 assert(FinalHeap:heap final=permanentWords(heap s)q 0(indRuleWords nh(W(Z.of_nat(ruleNfields record)))eh)).
 { rewrite <-Final,Memory;reflexivity. }
 assert(Preserved:PermanentPreserved(heap s)(heap final)q(W 11)).
 { rewrite FinalHeap;apply permanent_words_preserved;[exact Owned|change(0+11<=11);lia]. }
 assert(FinalState:TenSourceState names levels lists graph persistent scratch(heap final)handles nameHandles levelHandles raw).
 { eapply decl_source_state;try exact State;try reflexivity;apply permanent_declaration_frame;exact(permanent_preserved_frame _ _ _ _ Preserved). }
 destruct(rich_rule_value raw rich record name rhs Utf8 NameLookup TypeLookup)as[decoded[Rich Decode]].
 split;[reflexivity|split;[rewrite <-Final;reflexivity|split;[exact Preserved|split;[exact FinalState|]]]].
 exists decoded;split;[exact Rich|exists nh,(W(Z.of_nat(ruleNfields record))),eh,name,rhs;split].
 - intros index Bound;rewrite FinalHeap.
   apply(permanent_words_value (indRuleWords nh(W(Z.of_nat(ruleNfields record)))eh)(heap s)q(W 11)0 index _ Owned ltac:(change(0+11<=11);lia)).
   do 11(destruct index as[|index];[reflexivity|]);lia.
 - split;[exact(declaration_name_frame names levels lists graph persistent scratch _ _ handles nameHandles levelHandles raw State FinalState nh name NameMeaning)|split].
   + exact(declaration_expression_frame names levels lists graph persistent scratch _ _ handles nameHandles levelHandles raw State FinalState eh rhs TypeMeaning).
   + change(Z.of_nat(ruleNfields record)<wordModulus)in FieldsBound.
     rewrite U_W,Z.mod_small,Nat2Z.id;[exact Decode|lia].
Qed.
Print Assumptions checker_inductive_rule_install.
'''
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 source=ROOT/'con-agua-hol-light/artifact/staged/checker.prog'
 if hashlib.sha256(source.read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 _,functions=read_program(source);index=next(i for i,f in enumerate(functions)if f[0]=='parse_rule_d')
 text=TEXT.replace('@PARTS@',f'AguaCheckerSourcePart{index//32:03d}').replace('@RULE@',f'{index:04d}')
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerFrontInductiveRuleInstall.v').write_text(text)
 print('Generated complete original eleven-word rule installation with rich source RHS decoding.')
if __name__=='__main__':main()
