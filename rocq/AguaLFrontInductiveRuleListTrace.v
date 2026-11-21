(** Full original rule-list histories preserve earlier workspace objects and
    allocate exactly three words for each derived append, without wrapping. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLWordStoreFrame
 AguaLFrontInductiveWorkCode AguaLFrontInductiveFieldAllocCode AguaLFrontInductiveObjectCode AguaLFrontInductiveObjectLookups
 AguaLFrontInductiveObjectListIteration AguaLFrontInductiveObjectListTrace AguaLFrontInductiveRuleLookups AguaLFrontInductiveRuleAppend.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLWordStoreFrame
 AguaLFrontInductiveWorkCode AguaLFrontInductiveFieldAllocCode AguaLFrontInductiveObjectCode AguaLFrontInductiveObjectLookups
 AguaLFrontInductiveObjectListIteration AguaLFrontInductiveObjectListTrace AguaLFrontInductiveRuleLookups AguaLFrontInductiveRuleAppend.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveRuleListTrace.
Local Opaque U W add.
Theorem ind_rule_list_trace p calls s count signal final:
 lookup p "fld_alloc"=Some(exactIndFieldAlloc "ifr_alloc" "ifl_alloc")->
 lookup p "ifr_alloc"=Some(exactWorkAlloc 70)->lookup p "ifl_alloc"=Some(exactWorkAlloc 71)->
 lookup p "ind_obj"=Some exactIndObject->IndObjectLexicalLookups p->IndRuleLookups p->
 WordStoreClosed[70;71]%nat calls p->calls "ind_member"=true->
 IndObjectListTrace p s count signal final->
 Z.of_nat(List.length(AguaL.bytes(heap s)243))<wordModulus->
 WorkReady(heap s)71->locals s 1=W 3->locals s 8=W 3->
 WorkReady(heap final)71/\
 U(readWord(heap final)(tier0 71)(W 0))=U(readWord(heap s)(tier0 71)(W 0))+3*Z.of_nat count/\
 WordStoreFrame[71]%nat(heap s)(heap final)/\
 WorkPrefix(heap s)(heap final)71(readWord(heap s)(tier0 71)(W 0)).
Proof.
 intros AllocateCode Records Lists ObjectCode Lexical Fields Safe Member Trace.
 induction Trace as[s signal final Closed|s middle count signal final Bound Keep Skipped Tail IH|
 s middle count signal final fuel Bound Keep Added Tail IH];intros Size Ready Kind Width.
 - destruct Closed as[_[Heap _]];rewrite Heap;split;[exact Ready|split;[lia|split;[apply word_store_refl|intros index Index;reflexivity]]].
 - destruct Keep as[KindMiddle[BaseMiddle WidthMiddle]].
   destruct Skipped as[b[Byte[NotClose[NotObject[Heap[Counter Cursor]]]]]].
   assert(SizeMiddle:Z.of_nat(List.length(AguaL.bytes(heap middle)243))<wordModulus)by(rewrite Heap;exact Size).
   assert(ReadyMiddle:WorkReady(heap middle)71)by(rewrite Heap;exact Ready).
   rewrite Kind in KindMiddle;rewrite Width in WidthMiddle.
   pose proof(IH SizeMiddle ReadyMiddle KindMiddle WidthMiddle)as Last;rewrite Heap in Last;exact Last.
 - destruct Keep as[KindMiddle[BaseMiddle WidthMiddle]].
   destruct Added as[b[Byte[Object Append]]].
   destruct(ind_rule_append p calls fuel(setLoc s 5(W(UB b)))middle AllocateCode Records Lists
   ObjectCode Lexical Fields Safe Member Size Ready Kind Width Append)
   as[ReadyMiddle[HeaderMiddle[FrameMiddle[PrefixMiddle _]]]].
   cbn[setLoc heap]in HeaderMiddle,FrameMiddle,PrefixMiddle.
   assert(SizeMiddle:Z.of_nat(List.length(AguaL.bytes(heap middle)243))<wordModulus).
   { rewrite(word_store_bytes _ _ _ FrameMiddle);exact Size. }
   rewrite Kind in KindMiddle;rewrite Width in WidthMiddle.
   destruct(IH SizeMiddle ReadyMiddle KindMiddle WidthMiddle)as[LastReady[LastHeader[LastFrame LastPrefix]]].
   split;[exact LastReady|split;[rewrite LastHeader,HeaderMiddle,Nat2Z.inj_succ;lia|split]].
   + eapply word_store_trans;[exact FrameMiddle|exact LastFrame].
   + intros index Index;rewrite LastPrefix;[apply PrefixMiddle;exact Index|lia].
Qed.
End AguaLFrontInductiveRuleListTrace.
Print Assumptions AguaLFrontInductiveRuleListTrace.ind_rule_list_trace.
