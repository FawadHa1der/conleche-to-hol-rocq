#!/usr/bin/env python3
"""Pinned-source direct Frontend.applyLine correspondence for real let/projection execution."""
import argparse,hashlib
from pathlib import Path
from grow_clear_checker import ROOT,SOURCE_SHA
INTRO=r'''
From ConLeche Require Import Frontend Syntax ScanTypes AguaLFrontTripleSource AguaLFrontTripleExtraFrame AguaLFrontTripleLineFrame
 AguaLArenaExprMeaningExtension AguaLArenaExprMeaningReadback AguaLArenaExprPhysicalReadback
 AguaLArenaNameLevelState AguaLArenaNameMemorySyntax AguaLArenaLevelFuelExtension AguaLArenaLevelSyntax AguaLFrontMemoryExprTable AguaLFrontExprTable
 AguaLFrontDecodedCalls AguaLFrontDecodedIds AguaLFrontNatIds AguaLFrontSourceIds AguaLFrontTableFrame
 AguaLFrontSourceLinePayload AguaLFrontSourceLineResultPayload AguaLFrontNameTable AguaLFrontNameMeaning
 AguaCheckerSourceProgram AguaCheckerFrontLetProjObserved AguaCheckerFrontExpression AguaCheckerFrontExprPut AguaCheckerFrontExprIdEffects AguaCheckerFrontSparseRead AguaCheckerFrontIdDecoding.
Import AguaLFrontTripleSource AguaLFrontTripleExtraFrame AguaLFrontTripleLineFrame
 AguaLArenaExprMeaningExtension AguaLArenaExprMeaningReadback AguaLArenaExprPhysicalReadback
 AguaLArenaNameLevelState AguaLArenaNameMemorySyntax AguaLArenaLevelFuelExtension AguaLArenaLevelSyntax AguaLFrontMemoryExprTable AguaLFrontExprTable
 AguaLFrontDecodedCalls AguaLFrontDecodedIds AguaLFrontNatIds AguaLFrontSourceIds AguaLFrontTableFrame
 AguaLFrontSourceLinePayload AguaLFrontSourceLineResultPayload AguaLFrontNameTable AguaLFrontNameMeaning ScanTypes.
Local Opaque AguaCheckerSourceProgram exec invoke U W.
'''
def theorem(proj):
 stem,kind=('proj','TProj')if proj else('let','TLet')
 namearg='nameHandles 'if proj else''
 namepre='FrontNameTable(heap s)nameHandles(st_names st)->'if proj else''
 result=fr'''Theorem checker_apply_source_{stem}_actual names levels lists graph fuel s i x y z tag index a b c returned final {namearg}handles st:
 LineOutputWords(heap s)(LRExpr i(tripleSourceRecord {kind} x y z))tag index a b c->
 ExprObserved graph(heap s)->NameLevelState names levels(heap s)->TripleExprStores graph(heap s)->
 {namepre}FrontMemoryExprTable levels lists graph(heap s)handles(st_exprs st)->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram(Datatypes.S fuel))"apply_expr"[tag;index;a;b;c]s=Ok(returned,final)->
 returned=[W 0] /\locals final=locals s /\exists graph' value st',
 applyLine st(tripleFrontendLine {kind} i x y z)=inr st' /\NameLevelState names levels(heap final) /\ExprObserved graph'(heap final) /\
 TripleExprStores graph'(heap final) /\FrontMemoryExprTable levels lists graph'(heap final)((i,value)::handles)(st_exprs st') /\
 st_names st'=st_names st /\st_levels st'=st_levels st /\st_decls st'=st_decls st /\TripleLineFrame {kind}(heap s)(heap final).
Proof.
 intros Payload Observed Shared Stores {'Names 'if proj else''}[nameFuel[levelFuel Table]]Run.
 destruct(triple_source_payload {kind}(heap s)i x y z tag index a b c Payload)as[SourceIndex[Tag[SourceA[SourceB SourceC]]]];subst tag.
 destruct(checker_apply_expr_accepted fuel s(tripleSourceTag {kind})index a b c returned final Run)as[_[_[Fresh Rest]]].
 destruct(front_expr_table_fresh(denoteMemorySyntaxName(heap s)nameFuel)
 (denoteSyntaxLevel(denoteMemorySyntaxName(heap s)nameFuel)levels levelFuel)lists graph
 AguaCheckerSourceProgram fuel "expr_fresh" "esp_find"s index[W 0]s handles(st_exprs st)
 checker_expr_fresh_lookup checker_esp_find_lookup Table Fresh)as[_[_ Missing]].
 destruct(checker_apply_triple_stores {kind} graph(Datatypes.S fuel)s index a b c returned final Observed Stores Run)
 as[Returned [Locals [Index [ArgumentA [ArgumentB [ArgumentC [graph' [av [bv [cv [value [getFuel [Reads [AfterObserved [AfterStores [Ext [View [putFuel [built [writeValues [BuiltFrame Written]]]]]]]]]]]]]]]]]]]]].
 assert(SI:wordId index=i)by exact(SourceIndex Index).
 assert(SA:wordId a=x)by exact(SourceA ArgumentA);assert(SB:wordId b=y)by exact(SourceB ArgumentB);assert(SC:wordId c=z)by exact(SourceC ArgumentC).
 destruct Table as[Physical Decoded];destruct Reads as[ReadA[ReadB ReadC]].
'''
 if proj:
  result+=r''' destruct(front_name_table_get AguaCheckerSourceProgram getFuel "name_get" "nsp_find" s a[av]s nameHandles(st_names st)
 checker_name_get_lookup checker_nsp_find_lookup Names ReadA)as[_[foundName[name[ValuesA[FitA[LookupA[extraFuel NameMeaning]]]]]]].
 pose proof(f_equal(fun xs:list word=>hd(W 0)xs)ValuesA)as SameA;cbn[hd]in SameA;subst foundName.
 change(bv=b)in ReadB;subst bv.
'''
 for cap,word in ([('C','c')]if proj else[('A','a'),('B','b'),('C','c')]):
  result+=fr''' destruct(front_decoded_get Syntax.Expr(MemoryExprMeaning levels lists graph(heap s)nameFuel levelFuel)
 AguaCheckerSourceProgram getFuel "expr_get" 66(W 72)(MemoSchema 74(W 68))"esp_find"s {word}[{word}v]s handles(st_exprs st)
 checker_expr_get_lookup checker_esp_find_lookup Physical Decoded Read{cap})as[_[found{cap}[expr{cap}[Values{cap}[Fit{cap}[Lookup{cap} Meaning{cap}]]]]]].
 pose proof(f_equal(fun xs:list word=>hd(W 0)xs)Values{cap})as Same{cap};cbn[hd]in Same{cap};subst found{cap}.
'''
 result+=fr''' destruct(checker_front_expr_id_frame "expr_put" putFuel[index;value]built writeValues final ltac:(vm_compute;tauto)Written)as[_ Frame].
 pose proof(triple_extra_name_level_state {kind} names levels _ _ BuiltFrame Shared)as BeforePutState.
 pose proof(front_expr_id_shared_state names levels _ _ Frame BeforePutState)as FinalState.
'''
 nf='(Nat.max nameFuel extraFuel)'if proj else'nameFuel'
 result+=fr''' assert(ExtendMeaning:forall h v,MemoryExprMeaning levels lists graph(heap s)nameFuel levelFuel h v->
 MemoryExprMeaning levels lists graph'(heap final){nf} levelFuel h v).
 {{ exact(memory_expr_meaning_extend names levels lists graph graph'(heap s)(heap final)nameFuel levelFuel {nf} levelFuel
 (state_names _ _ _ Shared)(state_names _ _ _ FinalState)Ext {'(Nat.le_max_l _ _)'if proj else'(Nat.le_refl _)'}(Nat.le_refl _)). }}
'''
 expr='(EProj name y exprC)'if proj else'(ELet exprA exprB exprC)'
 result+=fr''' assert(NewMeaning:MemoryExprMeaning levels lists graph'(heap final){nf} levelFuel value{expr}).
'''
 if proj:
  result+=r''' { change(Z.to_nat(U b)=y)in SB;rewrite <-SB;apply proj_source_meaning with(av:=av)(cv:=cv).
   - rewrite <-(expr_view_readback graph'(heap final)value AfterObserved);exact View.
   - exact(memory_name_fuel_frame names(heap s)(heap final)extraFuel(Nat.max nameFuel extraFuel)
     (state_names _ _ _ Shared)(state_names _ _ _ FinalState)(Nat.le_max_r _ _)av name NameMeaning).
   - apply ExtendMeaning;exact MeaningC. }
'''
 else:
  result+=r''' { apply let_source_meaning with(av:=av)(bv:=bv)(cv:=cv).
   - rewrite <-(expr_view_readback graph'(heap final)value AfterObserved);exact View.
   - apply ExtendMeaning;exact MeaningA.
   - apply ExtendMeaning;exact MeaningB.
   - apply ExtendMeaning;exact MeaningC. }
'''
 result+=fr''' assert(BeforePut:FrontSourceTable 66(W 72)(MemoSchema 74(W 68))(heap built)handles).
 {{ apply front_table_frame_relation with(before:=heap s);[apply triple_extra_expr_table with(k:={kind});exact BuiltFrame|exact Physical]. }}
 destruct(checker_expr_source_put putFuel built index value writeValues final handles BeforePut
 (expr_meaning_fit _ _ _ _ _ _ NewMeaning)Written)as[_[_ Updated]].
 rewrite SI in Missing,Updated;rewrite SA in LookupA;{'rewrite SB in LookupB;'if not proj else''}rewrite SC in LookupC.
 split;[exact Returned|];split;[exact Locals|].
 exists graph',value,(mkStateD(st_names st)(st_levels st)((i,{expr})::st_exprs st)(st_decls st)).
 split;[apply {stem}_source_apply;assumption|];split;[exact FinalState|];split;[exact AfterObserved|];split;[exact AfterStores|];split.
 - exists {nf},levelFuel;split;[exact Updated|];apply decoded_ids_cons;[exact NewMeaning|].
   eapply decoded_ids_preserve;[exact ExtendMeaning|exact Decoded].
 - split;[reflexivity|];split;[reflexivity|];split;[reflexivity|];exists(heap built);split;assumption.
Qed.
Print Assumptions checker_apply_source_{stem}_actual.
'''
 return result

def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);args=p.parse_args()
 if hashlib.sha256((ROOT/'con-agua-hol-light/artifact/staged/checker.prog').read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 header=(ROOT/'rocq/AguaLFrontApplyTripleStores.v').read_text().split('Module AguaLFrontApplyTripleStores.')[0]
 args.output.mkdir(parents=True,exist_ok=True);target=args.output/'AguaCheckerFrontLetProjSourceActual.v'
 if target.exists():raise ValueError('refusing overwrite '+str(target))
 target.write_text(header+INTRO+theorem(False)+theorem(True));print('Generated direct source applyLine let/projection proofs.')
if __name__=='__main__':main()
