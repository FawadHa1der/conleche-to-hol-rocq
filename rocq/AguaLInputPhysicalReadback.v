(** Input bytes are disjoint from every physical name, universe-list and
    expression reader, including their complete recursive functions. *)
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaSchema AguaLArenaPool AguaLArenaNamePoolBytes AguaLArenaNamePhysical AguaLArenaPairFields AguaLInputView AguaLArenaNamePhysicalView AguaLArenaNameMemoryReadback
 AguaLArenaNameMemorySyntax AguaLArenaPoolReadback AguaLArenaUniverseListPhysical AguaLArenaUniverseListSyntax
 AguaLArenaExprPhysical AguaLArenaExprMemoryReadback AguaLArenaFullExprMemory.
Import X64Words AguaL AguaLArenaMemory AguaLArenaSchema AguaLArenaPool AguaLArenaNamePoolBytes AguaLArenaNamePhysical AguaLArenaPairFields AguaLInputView AguaLArenaNamePhysicalView AguaLArenaNameMemoryReadback
 AguaLArenaNameMemorySyntax AguaLArenaPoolReadback AguaLArenaUniverseListPhysical AguaLArenaUniverseListSyntax
 AguaLArenaExprPhysical AguaLArenaExprMemoryReadback AguaLArenaFullExprMemory.
Unset Implicit Arguments.
Module AguaLInputPhysicalReadback.
Local Opaque U W.
Lemma input_read_word input data m:readWord(inputMemory input data m)=readWord m.
Proof. unfold readWord;cbn[inputMemory words];reflexivity. Qed.
Lemma input_count input data m schema:count schema(inputMemory input data m)=count schema m.
Proof. unfold count;rewrite input_read_word;reflexivity. Qed.
Lemma input_field input data m schema:field schema(inputMemory input data m)=field schema m.
Proof. unfold field;rewrite input_read_word;reflexivity. Qed.
Lemma input_pool_read input data m:poolRead(inputMemory input data m)=poolRead m.
Proof. unfold poolRead;rewrite input_read_word;reflexivity. Qed.
Lemma input_name_pool input data m:namePoolBytes(inputMemory input data m)=namePoolBytes m.
Proof. unfold namePoolBytes;rewrite input_pool_read;reflexivity. Qed.
Lemma input_name_node input data m:physicalNameNode(inputMemory input data m)=physicalNameNode m.
Proof. unfold physicalNameNode;rewrite !input_count,!input_field,input_name_pool;reflexivity. Qed.
Lemma input_name_view input data m:physicalNameView(inputMemory input data m)=physicalNameView m.
Proof. unfold physicalNameView;rewrite input_read_word,input_name_node;reflexivity. Qed.
Local Opaque physicalNameView.
Lemma input_name_read input data m fuel:
 denoteMemoryName(inputMemory input data m)fuel=denoteMemoryName m fuel.
Proof.
 induction fuel as[|fuel IH];[reflexivity|].
 cbn[denoteMemoryName];rewrite input_name_view,IH;reflexivity.
Qed.
Lemma input_syntax_name input data m fuel:
 denoteMemorySyntaxName(inputMemory input data m)fuel=denoteMemorySyntaxName m fuel.
Proof. unfold denoteMemorySyntaxName;rewrite input_name_read;reflexivity. Qed.
Lemma input_pool_words_from input data m n:
 poolWordsFrom n(inputMemory input data m)=poolWordsFrom n m.
Proof. induction n as[|n IH];[reflexivity|];cbn[poolWordsFrom];rewrite input_pool_read,IH;reflexivity. Qed.
Lemma input_pool_words input data m o l:poolWords(inputMemory input data m)o l=poolWords m o l.
Proof. unfold poolWords;rewrite input_pool_words_from;reflexivity. Qed.
Lemma input_list_view input data m h:physicalUniverseListView(inputMemory input data m)h=physicalUniverseListView m h.
Proof. unfold physicalUniverseListView,physicalUniverseListRecord,universeListRecord;rewrite input_read_word,input_count,input_field.
 repeat match goal with|-context[poolWords(inputMemory _ _ _) _ _]=>rewrite input_pool_words end;reflexivity. Qed.
Lemma input_syntax_list input data levels m nf lf h:
 denoteMemoryUniverseList levels(inputMemory input data m)nf lf h=denoteMemoryUniverseList levels m nf lf h.
Proof. unfold denoteMemoryUniverseList;rewrite input_list_view,input_syntax_name;reflexivity. Qed.
Lemma input_expr_pool input data m:exprPoolWords(inputMemory input data m)=exprPoolWords m.
Proof. unfold exprPoolWords;rewrite input_pool_read;reflexivity. Qed.
Lemma input_expr_literal input data m:physicalExprLiteral(inputMemory input data m)=physicalExprLiteral m.
Proof. unfold physicalExprLiteral;rewrite input_field,input_expr_pool,input_name_pool;reflexivity. Qed.
Lemma input_packed_low input data m schema:packedFieldLow schema(inputMemory input data m)=packedFieldLow schema m.
Proof. unfold packedFieldLow;rewrite input_field;reflexivity. Qed.
Lemma input_packed_high input data m schema:packedFieldHigh schema(inputMemory input data m)=packedFieldHigh schema m.
Proof. unfold packedFieldHigh;rewrite input_field;reflexivity. Qed.
Lemma input_expr_fields input data m c:exprRecordFields c(inputMemory input data m)=exprRecordFields c m.
Proof. destruct c;unfold exprRecordFields;rewrite ?input_field,?input_packed_low,?input_packed_high,?input_expr_literal;reflexivity. Qed.
Lemma input_expr_record input data m c:physicalExprRecord c(inputMemory input data m)=physicalExprRecord c m.
Proof. unfold physicalExprRecord;rewrite input_count,input_expr_fields;reflexivity. Qed.
Lemma input_expr_narrow input data m:physicalExprNarrow(inputMemory input data m)=physicalExprNarrow m.
Proof. unfold physicalExprNarrow;rewrite !input_expr_record;reflexivity. Qed.
Lemma input_expr_view input data m:physicalExprView(inputMemory input data m)=physicalExprView m.
Proof. unfold physicalExprView;rewrite input_read_word,input_expr_record,input_expr_narrow;reflexivity. Qed.
Local Opaque physicalExprView.
Lemma input_expr_read N L names levels lists input data m fuel:
 denoteMemoryExpr N L names levels lists(inputMemory input data m)fuel=
 denoteMemoryExpr N L names levels lists m fuel.
Proof.
 induction fuel as[|fuel IH];[reflexivity|].
 cbn[denoteMemoryExpr];rewrite input_expr_view,IH;reflexivity.
Qed.
Lemma memory_expr_lists N L names levels before after m fuel:
 (forall h,before h=after h)->forall h,
 denoteMemoryExpr N L names levels before m fuel h=denoteMemoryExpr N L names levels after m fuel h.
Proof.
 intro Same;induction fuel as[|fuel IH];intro h;[reflexivity|].
 cbn[denoteMemoryExpr];destruct(physicalExprView m h)as[node|];[destruct node|];rewrite ?Same;repeat rewrite IH;reflexivity.
Qed.
Theorem input_full_expr input data levels m nf lf ef h:
 denoteFullMemoryExpr levels(inputMemory input data m)nf lf ef h=denoteFullMemoryExpr levels m nf lf ef h.
Proof.
 unfold denoteFullMemoryExpr;rewrite input_syntax_name,input_expr_read;f_equal.
 apply memory_expr_lists;intro handle;apply input_syntax_list.
Qed.
End AguaLInputPhysicalReadback.
Print Assumptions AguaLInputPhysicalReadback.input_full_expr.
