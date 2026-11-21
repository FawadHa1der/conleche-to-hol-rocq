#!/usr/bin/env python3
"""Refine original ind_rules_go without a supplied single-rule execution oracle."""
import argparse,hashlib
from pathlib import Path
from embed_checker import read_program
from grow_clear_checker import ROOT,SOURCE_SHA
TEXT=r'''
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import Frontend Syntax ScanTypes ExportC X64Words AguaL AguaLArenaMemory
 AguaLFrontTenSourceState AguaLFrontUtf8State AguaLFrontInductiveRuleVector AguaLFrontInductiveRuleVectorFrame
 AguaLFrontInductivePermanentOwnership AguaLFrontInductivePermanentGeometry AguaLFrontInductivePermanentRule
 AguaLFrontInductivePermanentRuleVector AguaLFrontInductiveRulesCode AguaLFrontInductiveRulesRun
 AguaLFrontInductiveRulesGeometry AguaLFrontInductiveRulesFrame
 AguaCheckerSourceProgram @PARTS@ AguaCheckerFrontInductiveRuleInstall.
Import ListNotations ScanTypes X64Words AguaL AguaLArenaMemory
 AguaLFrontTenSourceState AguaLFrontUtf8State AguaLFrontInductiveRuleVector AguaLFrontInductiveRuleVectorFrame
 AguaLFrontInductivePermanentOwnership AguaLFrontInductivePermanentGeometry AguaLFrontInductivePermanentRule
 AguaLFrontInductivePermanentRuleVector AguaLFrontInductiveRulesCode AguaLFrontInductiveRulesRun
 AguaLFrontInductiveRulesGeometry AguaLFrontInductiveRulesFrame.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Theorem checker_inductive_rules_go_definition:AguaCheckerSourceFn@GO@=exactIndRulesGo.
Proof. vm_compute;reflexivity. Qed.
Theorem checker_inductive_rules_go_lookup:lookup AguaCheckerSourceProgram "ind_rules_go"=Some exactIndRulesGo.
Proof. rewrite <-checker_inductive_rules_go_definition;vm_compute;reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram exec U W add mul.
Theorem checker_inductive_rules_go names levels lists graph persistent scratch fuel s lo source count index records handles nameHandles levelHandles raw rich returned final:
 U count<4294967296->U count=Z.of_nat(List.length records)->Utf8State raw rich->
 PermanentOwned(heap s)lo(mul(W 11)count)->
 TenSourceState names levels lists graph persistent scratch(heap s)handles nameHandles levelHandles raw->
 RuleVector(heap s)source records->U index<=U count->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"ind_rules_go"[lo;source;count;index]s=Ok(returned,final)->
 returned=[W 0]/\locals final=locals s/\PermanentPreserved(heap s)(heap final)lo(mul(W 11)count)/\
 PermanentBelow(heap s)(heap final)(U lo+11*U index)/\
 TenSourceState names levels lists graph persistent scratch(heap final)handles nameHandles levelHandles raw/\
 (forall position record,U index<=Z.of_nat position->nth_error records position=Some record->
  exists decoded,ExportC.ruleOf(ExportC.stateLk rich)record=inr decoded/\
  PermanentOwned(heap final)(permanentRuleAddress lo position)(W 11)/\
  PermanentRuleMeaning levels(heap final)(permanentRuleAddress lo position)decoded).
Proof.
 intros Count Length Utf8;revert s index returned final;induction fuel as[|fuel IH];intros s index returned final Owned State Vector Index Run.
 - unfold invoke in Run;rewrite checker_inductive_rules_go_lookup in Run;discriminate.
 - rewrite(ind_rules_go_run AguaCheckerSourceProgram fuel s lo source count index checker_inductive_rules_go_lookup)in Run.
   unfold indRulesGoRun in Run;destruct(U count<=?U index)eqn:Done.
   + apply Z.leb_le in Done;injection Run as <- <-;split;[reflexivity|split;[reflexivity|split;[apply permanent_preserved_refl;exact Owned|split;[apply permanent_below_refl|split;[exact State|]]]]].
     intros position record From Found;assert(Bound:(position<List.length records)%nat)by(apply nth_error_Some;rewrite Found;discriminate).
     exfalso;lia.
   + apply Z.leb_gt in Done.
     destruct(invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"parse_rule_d"[add lo(mul(W 11)index);add source(mul(W 3)index)]s)as[[values written]|error]eqn:Write;cbn[bind]in Run;[|discriminate].
     destruct(invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"ind_rules_go"[lo;source;count;add index(W 1)]written)as[[values' last]|error]eqn:Continue;cbn[bind]in Run;[|discriminate].
     injection Run as <- <-.
     assert(CurrentBound:(Z.to_nat(U index)<List.length records)%nat).
     { apply Nat2Z.inj_lt;rewrite Z2Nat.id by exact(proj1(U_range index));lia. }
     destruct(nth_error records(Z.to_nat(U index)))as[record|]eqn:Found;[|apply nth_error_None in Found;lia].
     destruct(Vector _ _ Found)as[RawOwned RawStored].
     destruct(rule_subrecord(heap s)lo count index Count Owned Done)as[Sub[Address Same]].
     rewrite rule_source_address in Write by lia.
     destruct(checker_inductive_rule_install names levels lists graph persistent scratch fuel s _ _ record values written handles nameHandles levelHandles raw rich Sub State Utf8 RawStored Write)
     as[Values[WrittenLocals[WritePreserved[WrittenState[decoded[Decoded Meaning]]]]]].
     destruct(rules_write_frame(heap s)(heap written)lo count index Count Owned Done WritePreserved)as[Whole Prefix].
     assert(RawVector:RuleVector(heap written)source records).
     { eapply rule_vector_frame;[exact(permanent_preserved_frame _ _ _ _ Whole)|simpl;intuition discriminate|exact Vector]. }
     assert(Next:U(add index(W 1))=U index+1)by(apply rule_index_increment with(count:=count);assumption).
     destruct(IH written(add index(W 1))values' last(permanent_preserved_owned _ _ _ _ Whole)WrittenState RawVector ltac:(rewrite Next;lia)Continue)
     as[Values'[LastLocals[Rest[RestPrefix[LastState Results]]]]].
     split;[reflexivity|split;[rewrite LastLocals;exact WrittenLocals|split]].
     * exact(permanent_preserved_trans _ _ _ _ _ Whole Rest).
     * split;[eapply permanent_below_trans;[exact Prefix|exact RestPrefix|rewrite Next;lia]|split;[exact LastState|]].
       intros position item From Item;destruct(Z.eq_dec(Z.of_nat position)(U index))as[Current|Later].
       -- assert(Equal:position=Z.to_nat(U index))by(rewrite <-Current,Nat2Z.id;reflexivity).
          subst position;rewrite Found in Item;injection Item as <-.
          exists decoded;split;[exact Decoded|split].
          ++ rewrite <-Same;eapply permanent_owned_growth;[exact(permanent_preserved_owned _ _ _ _ WritePreserved)|exact(proj1(permanent_preserved_owned _ _ _ _ Rest))|rewrite(permanent_preserved_header _ _ _ _ Rest);lia].
          ++ rewrite <-Same;eapply permanent_rule_below;[exact WrittenState|exact LastState|exact(permanent_preserved_owned _ _ _ _ WritePreserved)|exact Meaning|exact RestPrefix|rewrite Address,Next;lia].
       -- apply Results;[rewrite Next;lia|exact Item].
Qed.
Print Assumptions checker_inductive_rules_go.
'''
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 source=ROOT/'con-agua-hol-light/artifact/staged/checker.prog'
 if hashlib.sha256(source.read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 _,functions=read_program(source);index=next(i for i,f in enumerate(functions)if f[0]=='ind_rules_go')
 text=TEXT.replace('@PARTS@',f'AguaCheckerSourcePart{index//32:03d}').replace('@GO@',f'{index:04d}')
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerFrontInductiveRulesLoop.v').write_text(text)
 print('Generated original recursive rule installation and full physical suffix preservation.')
if __name__=='__main__':main()
