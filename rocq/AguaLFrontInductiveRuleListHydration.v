(** Complete actual rule-list histories hydrate the ordered strict source
    list, retaining earlier rule records across every later child execution. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLWordStoreFrame AguaLFrontInputList AguaLFrontSourceNatListWords
 ScanTypes ScanCursor AguaLFrontInductiveWorkCode AguaLFrontInductiveFieldAllocCode AguaLFrontInductiveObjectCode AguaLFrontInductiveObjectLookups
 AguaLFrontInductiveObjectListIteration AguaLFrontInductiveObjectListTrace AguaLFrontInductiveRuleLookups AguaLFrontInductiveRuleAppend
 AguaLFrontInductiveRuleAppendHydration AguaLFrontInductiveRuleVector AguaLFrontInductiveRuleListSource AguaLFrontInductiveListCursor
 AguaLFrontInductiveRuleSourceBounds.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLWordStoreFrame AguaLFrontInputList AguaLFrontSourceNatListWords
 ScanTypes AguaLFrontInductiveWorkCode AguaLFrontInductiveFieldAllocCode AguaLFrontInductiveObjectCode AguaLFrontInductiveObjectLookups
 AguaLFrontInductiveObjectListIteration AguaLFrontInductiveObjectListTrace AguaLFrontInductiveRuleLookups AguaLFrontInductiveRuleAppend
 AguaLFrontInductiveRuleAppendHydration AguaLFrontInductiveRuleVector AguaLFrontInductiveRuleListSource AguaLFrontInductiveListCursor
 AguaLFrontInductiveRuleSourceBounds.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveRuleListHydration.
Local Opaque U W add.
Theorem ind_rule_list_trace_hydration p calls s count signal final:
 lookup p "fld_alloc"=Some(exactIndFieldAlloc "ifr_alloc" "ifl_alloc")->
 lookup p "ifr_alloc"=Some(exactWorkAlloc 70)->lookup p "ifl_alloc"=Some(exactWorkAlloc 71)->
 lookup p "ind_obj"=Some exactIndObject->IndObjectLexicalLookups p->IndRuleLookups p->
 WordStoreClosed[70;71]%nat calls p->calls "ind_member"=true->IndObjectListTrace p s count signal final->
 forall base acc want records ending,
 Z.of_nat(List.length(AguaL.bytes(heap s)243))<wordModulus->WorkReady(heap s)71->locals s 1=W 3->locals s 8=W 3->
 U(readWord(heap s)(tier0 71)(W 0))=U base-1+3*Z.of_nat(List.length acc)->
 RuleVector(heap s)base(rev acc)->
 ruleListLoop(frontInput(heap s))(Z.to_nat(U(locals s 2)))acc want=Some(records,ending)->
 exists total,signal=Returned[locals s 3;total;W(Z.of_nat ending)]/\RuleVector(heap final)base records/\
 (List.length records=List.length acc+count)%nat.
Proof.
 intros AllocateCode Records Lists ObjectCode Lexical Fields Safe Member Trace.
 induction Trace as[s signal final Closed|s middle count signal final Bound Keep Skipped Tail IH|
 s middle count signal final fuel Bound Keep Added Tail IH];intros base acc want records ending Size Ready Kind Width Header Vector Parsed.
 - destruct Closed as[Signal[Heap[Bound[b[Byte Close]]]]].
   pose proof(list_cursor_bound _ _ Size Bound)as Inside.
   pose proof(proj1(list_cursor_byte_is _ _ _ 93 Byte ltac:(lia))Close)as SourceClose.
   change(ScanCursor.byteAt(frontInput(heap s))(Z.to_nat(U(locals s 2)))=93%nat)in SourceClose.
   destruct(rule_list_source_close _ _ _ _ _ _ Inside SourceClose Parsed)as[RecordsResult Ending].
   subst records ending;exists(locals s 4);split.
   + rewrite Signal;rewrite <-(list_cursor_word(locals s 2))at 1;rewrite natural_increment;reflexivity.
   + split;[rewrite Heap;exact Vector|rewrite rev_length;lia].
 - destruct Keep as[KindMiddle[BaseMiddle WidthMiddle]].
   destruct Skipped as[b[Byte[NotClose[NotObject[Heap[Counter Cursor]]]]]].
   pose proof(list_cursor_bound _ _ Size Bound)as Inside.
   assert(SourceNotClose:ScanCursor.byteAt(frontInput(heap s))(Z.to_nat(U(locals s 2)))<>93%nat).
   { intro Equal;apply NotClose;apply(proj2(list_cursor_byte_is _ _ _ 93 Byte ltac:(lia)));exact Equal. }
   assert(SourceNotObject:ScanCursor.byteAt(frontInput(heap s))(Z.to_nat(U(locals s 2)))<>123%nat).
   { intro Equal;apply NotObject;apply(proj2(list_cursor_byte_is _ _ _ 123 Byte ltac:(lia)));exact Equal. }
   destruct(rule_list_source_skip _ _ _ _ _ _ Inside SourceNotClose SourceNotObject Parsed)as[nextWant Rest].
   assert(Next:ruleListLoop(frontInput(heap middle))(Z.to_nat(U(locals middle 2)))acc nextWant=Some(records,ending)).
   { rewrite Heap,Cursor,(list_cursor_next(heap s)(locals s 2)Bound);exact Rest. }
   assert(SizeMiddle:Z.of_nat(List.length(AguaL.bytes(heap middle)243))<wordModulus)by(rewrite Heap;exact Size).
   assert(ReadyMiddle:WorkReady(heap middle)71)by(rewrite Heap;exact Ready).
   assert(HeaderMiddle:U(readWord(heap middle)(tier0 71)(W 0))=U base-1+3*Z.of_nat(List.length acc))by(rewrite Heap;exact Header).
   assert(VectorMiddle:RuleVector(heap middle)base(rev acc))by(rewrite Heap;exact Vector).
   rewrite Kind in KindMiddle;rewrite Width in WidthMiddle.
   destruct(IH base acc nextWant records ending SizeMiddle ReadyMiddle KindMiddle WidthMiddle HeaderMiddle VectorMiddle Next)
   as[total[Returned[Stored Count]]];exists total;rewrite BaseMiddle in Returned;split;[exact Returned|split;assumption].
 - destruct Keep as[KindMiddle[BaseMiddle WidthMiddle]].
   destruct Added as[b[Byte[Object Append]]].
   pose proof(list_cursor_bound _ _ Size Bound)as Inside.
   pose proof(proj1(list_cursor_byte_is _ _ _ 123 Byte ltac:(lia))Object)as SourceObject.
   change(ScanCursor.byteAt(frontInput(heap s))(Z.to_nat(U(locals s 2)))=123%nat)in SourceObject.
   destruct(rule_list_source_object _ _ _ _ _ _ Inside SourceObject Parsed)as[record[endpoint[Child[Progress Rest]]]].
   destruct(ind_rule_append p calls fuel(setLoc s 5(W(UB b)))middle AllocateCode Records Lists ObjectCode Lexical Fields Safe Member
   Size Ready Kind Width Append)as[ReadyMiddle[Growth[Frame[Prefix[Fresh Owned]]]]].
   cbn[setLoc heap]in Growth,Frame,Prefix,Fresh.
   destruct(ind_rule_append_hydration p calls fuel(setLoc s 5(W(UB b)))middle(Z.to_nat(U(locals s 2)))record endpoint
   AllocateCode Records Lists ObjectCode Lexical Fields Safe Member Size Ready Kind Width
   ltac:(cbn[locals setLoc Nat.eqb];symmetry;apply list_cursor_word)Child Append)as[Stored Cursor].
   assert(Address:ruleAddress base(List.length(rev acc))=locals middle 7).
   { unfold ruleAddress;rewrite rev_length;replace(U base+3*Z.of_nat(List.length acc))with(U(locals middle 7))by lia;apply W_U. }
   assert(VectorMiddle:RuleVector(heap middle)base(rev(record::acc))).
   { cbn[rev];apply rule_vector_snoc.
     - eapply rule_vector_retained;[exact Vector|exact ReadyMiddle|lia|exact Prefix].
     - rewrite Address;exact Owned.
     - rewrite Address;exact Stored. }
   assert(HeaderMiddle:U(readWord(heap middle)(tier0 71)(W 0))=U base-1+3*Z.of_nat(List.length(record::acc))).
   { cbn[List.length];rewrite Nat2Z.inj_succ;lia. }
   assert(Input:frontInput(heap middle)=frontInput(heap s))by(unfold frontInput;rewrite(word_store_bytes _ _ _ Frame);reflexivity).
   assert(SizeMiddle:Z.of_nat(List.length(AguaL.bytes(heap middle)243))<wordModulus).
   { rewrite(word_store_bytes _ _ _ Frame);exact Size. }
   pose proof(rule_source_endpoint_bound _ _ _ _ Child)as EndBound.
   assert(Length:List.length(frontInput(heap s))=List.length(AguaL.bytes(heap s)243))by(unfold frontInput;apply length_map).
   assert(Next:ruleListLoop(frontInput(heap middle))(Z.to_nat(U(locals middle 2)))(record::acc)false=Some(records,ending)).
   { rewrite Input,Cursor,U_W,Z.mod_small by lia;rewrite Nat2Z.id;exact Rest. }
   rewrite Kind in KindMiddle;rewrite Width in WidthMiddle.
   destruct(IH base(record::acc)false records ending SizeMiddle ReadyMiddle KindMiddle WidthMiddle HeaderMiddle VectorMiddle Next)
   as[total[Returned[FinalVector Count]]];exists total;rewrite BaseMiddle in Returned;split;[exact Returned|split;[exact FinalVector|]].
   cbn[List.length]in Count;lia.
Qed.
End AguaLFrontInductiveRuleListHydration.
Print Assumptions AguaLFrontInductiveRuleListHydration.ind_rule_list_trace_hydration.
