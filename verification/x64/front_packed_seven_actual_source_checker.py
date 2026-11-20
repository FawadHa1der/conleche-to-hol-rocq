#!/usr/bin/env python3
"""Connect actual packed source application through real mk wrappers and physical readback."""
import argparse,hashlib
from pathlib import Path
from grow_clear_checker import ROOT,SOURCE_SHA
TEXT=r'''
From ConLeche Require Import AguaLFrontTripleExprStores AguaLFrontBasicLineFrame AguaCheckerFrontExprIdEffects.
Import AguaLFrontTripleExprStores AguaLFrontBasicLineFrame.
From ConLeche Require Import Frontend Syntax ScanTypes AguaLFrontApplyPackedSevenStores AguaLFrontPackedSource AguaLFrontPackedExtraFrame
 AguaLArenaExprMeaningExtension AguaLArenaExprMeaningReadback AguaLArenaExprPhysicalReadback
 AguaLArenaNameLevelState AguaLArenaNameMemorySyntax AguaLArenaLevelSyntax AguaLFrontMemoryExprTable AguaLFrontExprTable
 AguaLFrontDecodedCalls AguaLFrontDecodedIds AguaLFrontNatIds AguaLFrontSourceIds AguaLFrontTableFrame
 AguaLFrontSourceLinePayload AguaLFrontSourceLineResultPayload
 AguaCheckerSourceProgram AguaCheckerSourcePart013 AguaCheckerPackedIntern AguaCheckerPackedPush AguaCheckerKeyedFind
 AguaCheckerFrontExpression AguaCheckerFrontExpressionChildren AguaCheckerFrontSparseRead AguaCheckerFrontExprIdEffects AguaCheckerFrontExprPut AguaCheckerFrontMkPacked.
Import AguaLFrontApplyPackedSevenStores AguaLFrontPackedSource AguaLFrontPackedExtraFrame AguaLArenaExprMeaningExtension AguaLArenaExprMeaningReadback AguaLArenaExprPhysicalReadback
 AguaLArenaNameLevelState AguaLArenaNameMemorySyntax AguaLArenaLevelSyntax AguaLFrontMemoryExprTable AguaLFrontExprTable
 AguaLFrontDecodedCalls AguaLFrontDecodedIds AguaLFrontNatIds AguaLFrontSourceIds AguaLFrontTableFrame
 AguaLFrontSourceLinePayload AguaLFrontSourceLineResultPayload ScanTypes.
Definition checkerPackedFirst k:=match k with PApp=>W 4|PLam=>W 28|PForall=>W 30 end.
Definition checkerPackedSecond k:=match k with PApp=>W 5|PLam=>W 29|PForall=>W 31 end.
Definition checkerPackedUpdate k:=match k with PApp=>checker_mk_app_update|PLam=>checker_mk_lam_update|PForall=>checker_mk_forall_update end.
Theorem checker_packed_update_safe k:metadataSafeb(packedMetadataColumn k)5 "der_b"(checkerPackedUpdate k)=true.
Proof. destruct k;first[exact checker_mk_app_metadata|exact checker_mk_lam_metadata|exact checker_mk_forall_metadata]. Qed.
Theorem checker_packed_mk_lookup k:lookup AguaCheckerSourceProgram(packedConstructorName k "mk_app" "mk_lam" "mk_forall")=
 Some(exactMkPacked(packedConstructorName k "intern_app" "intern_lam" "intern_forall")(checkerPackedFirst k)(checkerPackedSecond k)(checkerPackedUpdate k)).
Proof. destruct k;first[exact checker_mk_app_lookup|exact checker_mk_lam_lookup|exact checker_mk_forall_lookup]. Qed.
Theorem checker_packed_intern_lookup k:lookup AguaCheckerSourceProgram(packedConstructorName k "intern_app" "intern_lam" "intern_forall")=
 Some(exactPackedIntern(packedConstructorName k "app_find" "lam_find" "forall_find")
 (packedConstructorName k "app_push" "lam_push" "forall_push")(packedPersistentBase k)(packedScratchBase k)).
Proof. destruct k;first[exact checker_intern_app_complete_lookup|exact checker_intern_lam_complete_lookup|exact checker_intern_forall_complete_lookup]. Qed.
Theorem checker_packed_find_lookup k:lookup AguaCheckerSourceProgram(packedConstructorName k "app_find" "lam_find" "forall_find")=
 Some(exactKeyedFind(slotArray(constructorSchema(packedExprConstructor k)))2).
Proof. destruct k;first[exact checker_app_find_keyed_lookup|exact checker_lam_find_keyed_lookup|exact checker_forall_find_keyed_lookup]. Qed.
Theorem checker_packed_push_lookup k:lookup AguaCheckerSourceProgram(packedConstructorName k "app_push" "lam_push" "forall_push")=
 Some(completePackedPush(constructorSchema(packedExprConstructor k))).
Proof. destruct k;first[exact checker_app_push_complete_lookup|exact checker_lam_push_complete_lookup|exact checker_forall_push_complete_lookup]. Qed.
Local Opaque AguaCheckerSourceProgram exec invoke U W.
Theorem checker_apply_packed_seven_stores k graph fuel s index a b c returned final:
 ExprObserved graph(heap s)->
 TripleExprStores graph(heap s)->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"apply_expr"[packedSourceTag k;index;a;b;c]s=Ok(returned,final)->
 returned=[W 0] /\ locals final=locals s /\ index<>W 18446744073709551615 /\
 a<>W 18446744073709551615 /\ b<>W 18446744073709551615 /\
 exists graph' av bv value getFuel,
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram getFuel)"expr_get"[a]s=Ok([av],s) /\
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram getFuel)"expr_get"[b]s=Ok([bv],s) /\
 ExprObserved graph'(heap final) /\
 TripleExprStores graph'(heap final) /\
 ExprViewsExtend graph graph' /\ physicalExprView(heap final)value=Some(packedExprNode k av bv) /\
 exists putFuel built writeValues,ExtraConstructorFrame(packedExprConstructor k)(packedMetadataColumn k)(heap s)(heap built) /\
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram putFuel)"expr_put"[index;value]built=Ok(writeValues,final).
Proof.
 intros Observed Store Run;exact(apply_packed_seven_stores k graph AguaCheckerSourceProgram checkerFrontExprIdCalls fuel
 AguaCheckerSourceFn0421(checkerPackedFirst k)(checkerPackedSecond k)(checkerPackedUpdate k)s index a b c returned final
 Observed Store checker_apply_expr_lookup checker_expr_fresh_lookup checker_esp_find_lookup checker_expr_get_lookup
 checker_expr_node_lookup checker_node_bin_lookup checker_der_b_lookup checker_der_b_read_only(checker_packed_update_safe k)
 (checker_packed_mk_lookup k)(checker_packed_intern_lookup k)(checker_packed_find_lookup k)(checker_packed_push_lookup k)
 checker_front_expr_id_closed ltac:(vm_compute;reflexivity)Run).
Qed.
Print Assumptions checker_apply_packed_seven_stores.
Theorem checker_apply_source_packed_seven k names levels lists graph fuel s i x y tag index a b c returned final handles st:
 LineOutputWords(heap s)(LRExpr i(packedSourceRecord k x y))tag index a b c->
 ExprObserved graph(heap s)->NameLevelState names levels(heap s)->
 TripleExprStores graph(heap s)->
 FrontMemoryExprTable levels lists graph(heap s)handles(st_exprs st)->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram(Datatypes.S fuel))"apply_expr"[tag;index;a;b;c]s=Ok(returned,final)->
 returned=[W 0] /\locals final=locals s /\exists graph' value st',
 applyLine st(packedFrontendLine k i x y)=inr st' /\NameLevelState names levels(heap final) /\ExprObserved graph'(heap final) /\
 TripleExprStores graph'(heap final) /\
 FrontMemoryExprTable levels lists graph'(heap final)((i,value)::handles)(st_exprs st') /\
 st_names st'=st_names st /\st_levels st'=st_levels st /\st_decls st'=st_decls st /\BasicLineFrame(heap s)(heap final).
Proof.
 intros Payload Observed Shared Store[nameFuel[levelFuel Table]]Run.
 destruct(packed_source_payload k(heap s)i x y tag index a b c Payload)as[SourceIndex[Tag[SourceArgumentA SourceArgumentB]]];subst tag.
 destruct(checker_apply_expr_accepted fuel s(packedSourceTag k)index a b c returned final Run)as[_[_[Fresh Rest]]].
 destruct(front_expr_table_fresh(denoteMemorySyntaxName(heap s)nameFuel)
 (denoteSyntaxLevel(denoteMemorySyntaxName(heap s)nameFuel)levels levelFuel)lists graph
 AguaCheckerSourceProgram fuel "expr_fresh" "esp_find"s index[W 0]s handles(st_exprs st)
 checker_expr_fresh_lookup checker_esp_find_lookup Table Fresh)as[_[_ Missing]].
 destruct(checker_apply_packed_seven_stores k graph(Datatypes.S fuel)s index a b c returned final Observed Store Run)
 as[Returned[Locals[Index[ArgumentA[ArgumentB[graph'[av[bv[value[getFuel[ReadA[ReadB[AfterObserved[AfterStore[Ext[View[putFuel[built[writeValues[BuiltFrame Written]]]]]]]]]]]]]]]]]]]].
 assert(SI:wordId index=i)by exact(SourceIndex Index).
 assert(SA:wordId a=x)by exact(SourceArgumentA ArgumentA);assert(SB:wordId b=y)by exact(SourceArgumentB ArgumentB).
 destruct Table as[Physical Decoded].
 destruct(front_decoded_get Syntax.Expr(MemoryExprMeaning levels lists graph(heap s)nameFuel levelFuel)
 AguaCheckerSourceProgram getFuel "expr_get" 66(W 72)(MemoSchema 74(W 68))"esp_find"s a[av]s handles(st_exprs st)
 checker_expr_get_lookup checker_esp_find_lookup Physical Decoded ReadA)as[_[foundA[exprA[ValuesA[FitA[SourceA MeaningA]]]]]].
 pose proof(f_equal(fun xs:list word=>hd(W 0)xs)ValuesA)as SameA;cbn[hd]in SameA;subst foundA.
 destruct(front_decoded_get Syntax.Expr(MemoryExprMeaning levels lists graph(heap s)nameFuel levelFuel)
 AguaCheckerSourceProgram getFuel "expr_get" 66(W 72)(MemoSchema 74(W 68))"esp_find"s b[bv]s handles(st_exprs st)
 checker_expr_get_lookup checker_esp_find_lookup Physical Decoded ReadB)as[_[foundB[exprB[ValuesB[FitB[SourceB MeaningB]]]]]].
 pose proof(f_equal(fun xs:list word=>hd(W 0)xs)ValuesB)as SameB;cbn[hd]in SameB;subst foundB.
 destruct(checker_front_expr_id_frame "expr_put" putFuel[index;value]built writeValues final ltac:(vm_compute;tauto)Written)as[_ Frame].
 pose proof(packed_extra_name_level_state k names levels _ _ BuiltFrame Shared)as BeforePutState.
 pose proof(front_expr_id_shared_state names levels _ _ Frame BeforePutState)as FinalState.
 assert(ExtendMeaning:forall h v,MemoryExprMeaning levels lists graph(heap s)nameFuel levelFuel h v->
 MemoryExprMeaning levels lists graph'(heap final)nameFuel levelFuel h v).
 { exact(memory_expr_meaning_extend names levels lists graph graph'(heap s)(heap final)nameFuel levelFuel nameFuel levelFuel
 (state_names _ _ _ Shared)(state_names _ _ _ FinalState)Ext(Nat.le_refl _)(Nat.le_refl _)). }
 assert(NewMeaning:MemoryExprMeaning levels lists graph'(heap final)nameFuel levelFuel value(packedSyntax k exprA exprB)).
 { apply packed_source_meaning with(av:=av)(bv:=bv).
   - rewrite <-(expr_view_readback graph'(heap final)value AfterObserved);exact View.
   - apply ExtendMeaning;exact MeaningA.
   - apply ExtendMeaning;exact MeaningB. }
 assert(BeforePut:FrontSourceTable 66(W 72)(MemoSchema 74(W 68))(heap built)handles).
 { apply front_table_frame_relation with(before:=heap s);[apply packed_extra_expr_table with(k:=k);exact BuiltFrame|exact Physical]. }
 destruct(checker_expr_source_put putFuel built index value writeValues final handles BeforePut
 (expr_meaning_fit _ _ _ _ _ _ NewMeaning)Written)as[_[_ Updated]].
 rewrite SI in Missing,Updated;rewrite SA in SourceA;rewrite SB in SourceB.
 split;[exact Returned|];split;[exact Locals|].
 exists graph',value,(mkStateD(st_names st)(st_levels st)((i,packedSyntax k exprA exprB)::st_exprs st)(st_decls st)).
 split;[apply packed_source_apply;assumption|];split;[exact FinalState|];split;[exact AfterObserved|];split;[exact AfterStore|];split.
 - exists nameFuel,levelFuel;split;[exact Updated|];apply decoded_ids_cons;[exact NewMeaning|].
   eapply decoded_ids_preserve;[exact ExtendMeaning|exact Decoded].
 - split;[reflexivity|];split;[reflexivity|];split;[reflexivity|].
   exists(heap built);split;[right;right;exists k;exact BuiltFrame|exact Frame].
Qed.
Print Assumptions checker_apply_source_packed_seven.
'''
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);args=p.parse_args()
 if hashlib.sha256((ROOT/'con-agua-hol-light/artifact/staged/checker.prog').read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 header=(ROOT/'rocq/AguaLFrontApplyPackedSevenStores.v').read_text().split('Module AguaLFrontApplyPackedSevenStores.')[0]
 args.output.mkdir(parents=True,exist_ok=True);(args.output/'AguaCheckerFrontPackedSevenSource.v').write_text(header+TEXT)
 print('Generated actual packed source application with real metadata wrappers and child reads.')
if __name__=='__main__':main()
