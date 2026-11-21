(** Complete original rule-object histories store the full strict source
    RuleRec. Field calls and physical writes are obtained from execution. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLWordStoreFrame AguaLFrontInputList AguaLFrontKeyOracle
 AguaLFrontSourceMemberBounds AguaLFrontSourceNatListWords AguaLFrontInductiveObjectStepModel AguaLFrontInductiveObjectTrace
 AguaLFrontInductiveRuleOwnership AguaLFrontInductiveRuleLookups AguaLFrontInductiveRuleSeen
 AguaLFrontInductiveRuleMemberSource AguaLFrontInductiveRuleSourceStep.
Import ListNotations X64Words AguaL AguaLWordStoreFrame AguaLFrontInputList AguaLFrontKeyOracle
 AguaLFrontSourceMemberBounds AguaLFrontSourceNatListWords AguaLFrontInductiveObjectStepModel AguaLFrontInductiveObjectTrace
 AguaLFrontInductiveRuleOwnership AguaLFrontInductiveRuleLookups AguaLFrontInductiveRuleSeen
 AguaLFrontInductiveRuleMemberSource AguaLFrontInductiveRuleSourceStep.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveRuleHydration.
Local Opaque U W add.
Theorem ind_rule_trace_hydration p s want count signal final:
 IndRuleLookups p->IndObjectTrace p s want count signal final->forall base seen record result ending,
 locals s 1=W 3->locals s 2=base->RuleOwned(heap s)base->RuleSeen(heap s)base seen record->
 Z.of_nat(List.length(AguaL.bytes(heap s)243))<wordModulus->
 ruleLoop(frontInput(heap s))(Z.to_nat(U(locals s 0)))want seen record=Some(result,ending)->
 signal=Returned[W(Z.of_nat ending)]/\RuleStored(heap final)base result.
Proof.
 intros Lookups Trace;induction Trace as[s want position trailing signal final View Returned Heap|
 s want position key start middle count signal final fuel View Result Frame Trace IH];
 intros base seen record result ending Kind Base Owned Seen Size Parsed.
 - destruct(rule_source_close _ _ _ _ _ _ _ _ _ View Parsed)as[Complete[Record Ending]].
   subst result ending;split;[rewrite Returned,natural_increment;reflexivity|].
   rewrite Heap;exact(rule_seen_complete _ _ _ _ Seen Complete).
 - destruct(rule_source_field _ _ _ _ _ _ _ _ _ _ View Parsed)
   as[index[value[endpoint[Key[Fresh[Natural[Progress Rest]]]]]]].
   destruct Result as[Normal[values[after[Call[CallProgress Middle]]]]].
   rewrite Kind,Base in Call.
   destruct(member_field_bounds _ _ _ _ _ _ View)as[_ Bounds].
   destruct(ind_rule_member_source p fuel s base position key start index seen record value endpoint values after
   Lookups Owned Seen Key Size Bounds Natural Call)as[Values[Locals[Range[Preserved NextSeen]]]].
   destruct(ind_object_field_registers s(heap after)values position key start)
   as[MiddleHeap[MiddleCursor[MiddleKind[MiddleBase MiddleWant]]]].
   assert(HeapMiddle:heap middle=heap after)by(rewrite Middle;exact MiddleHeap).
   assert(KindMiddle:locals middle 1=W 3)by(rewrite Middle,MiddleKind;exact Kind).
   assert(BaseMiddle:locals middle 2=base)by(rewrite Middle,MiddleBase;exact Base).
   assert(OwnedMiddle:RuleOwned(heap middle)base)by(rewrite HeapMiddle;exact(rule_preserved_owned _ _ _ Preserved)).
   assert(SeenMiddle:RuleSeen(heap middle)base(Nat.lor seen(2^index))(ruleSet record index value))by(rewrite HeapMiddle;exact NextSeen).
   assert(Bytes:AguaL.bytes(heap middle)243=AguaL.bytes(heap s)243)by(exact(word_store_bytes _ _ _ Frame 243%nat)).
   assert(Input:frontInput(heap middle)=frontInput(heap s))by(unfold frontInput;rewrite Bytes;reflexivity).
   assert(SizeMiddle:Z.of_nat(List.length(AguaL.bytes(heap middle)243))<wordModulus)by(rewrite Bytes;exact Size).
   assert(Length:List.length(frontInput(heap s))=List.length(AguaL.bytes(heap s)243))by(unfold frontInput;apply length_map).
   destruct(rule_source_natural_bounds _ _ _ _ Natural)as[_ EndpointBound].
   assert(EndpointRange:Z.of_nat endpoint<wordModulus)by lia.
   assert(Cursor:Z.to_nat(U(locals middle 0))=endpoint).
   { rewrite Middle,MiddleCursor,Values;cbn[hd].
     rewrite U_W,Z.mod_small by lia;apply Nat2Z.id. }
   apply(IH base(Nat.lor seen(2^index))(ruleSet record index value)result ending KindMiddle BaseMiddle OwnedMiddle SeenMiddle SizeMiddle).
   rewrite Input,Cursor;exact Rest.
Qed.
End AguaLFrontInductiveRuleHydration.
Print Assumptions AguaLFrontInductiveRuleHydration.ind_rule_trace_hydration.
