(** Exact full line_rec dispatch. All local branch contracts will be
    constructed from the pinned emitted callees at the invocation boundary. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLFrontLineRecCode AguaLFrontLineRecClose AguaLFrontLineRecNumericCalls AguaLFrontLineRecNumeric AguaLFrontLineRecStructured AguaLFrontLineRecExpression AguaLFrontLineRecLiteral AguaLFrontLineRecDeclaration AguaLFrontLineRecMeta AguaLFrontMemberTotal.
Import ListNotations X64Words X64CompilerBin AguaL AguaLFrontLineRecCode AguaLFrontLineRecClose AguaLFrontLineRecNumericCalls AguaLFrontLineRecNumeric AguaLFrontLineRecStructured AguaLFrontLineRecExpression AguaLFrontLineRecLiteral AguaLFrontLineRecDeclaration AguaLFrontLineRecMeta AguaLFrontMemberTotal.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontLineRecDispatch.
Record LineRecReaders:={
 lineListReader:mem->word->list word;
 linePairReader:mem->word->list word;
 lineRecordReader:mem->word->word->word->list word;
 lineQuotedReader:mem->word->word;
 lineStringReader:mem->word->word;
 lineDeclReader:string->mem->word->word;
 lineMetaReader:mem->word->word->list word}.
Record LineRecCalls p call readers m:Prop:={
 line_numeric:LineNumericCalls p call m;
 line_structured:LineStructuredCalls p call(lineListReader readers)(linePairReader readers)(lineRecordReader readers)m;
 line_literal:LineLiteralCalls p call(lineQuotedReader readers)(lineStringReader readers)m;
 line_declaration:LineDeclCalls p call(lineDeclReader readers)m;
 line_metadata:LineMetaCall p call(lineMetaReader readers)m;
 line_member:forall s index want,heap s=m->invoke p call "next_member"[index;want]s=Ok(nextMemberValue m index want,s)}.
Definition lineIndexTest key:=eqb key(W 21)||eqb key(W 19)||eqb key(W 18).
Definition lineScalarTest key:=eqb key(W 7)||eqb key(W 55)||eqb key(W 59)||eqb key(W 46).
Definition linePairTest key:=eqb key(W 32)||eqb key(W 20).
Definition lineNameTest key:=eqb key(W 56)||eqb key(W 38).
Definition lineExprTest key:=eqb key(W 2)||eqb key(W 29)||eqb key(W 14)||eqb key(W 30)||eqb key(W 9)||eqb key(W 48).
Definition lineLiteralTest key:=eqb key(W 35)||eqb key(W 57).
Definition lineDeclTest key:=eqb key(W 4)||eqb key(W 12)||eqb key(W 60)||eqb key(W 45)||eqb key(W 49)||eqb key(W 23).
Definition lineMetaTest key:=eqb key(W 33).
Definition lineRecDispatchModel readers s:=
 if lineIndexTest(locals s 11%nat)then lineRecIndexModel s else
 if lineScalarTest(locals s 11%nat)then lineRecScalarModel s else
 if linePairTest(locals s 11%nat)then lineRecPairModel(lineListReader readers)(linePairReader readers)s else
 if lineNameTest(locals s 11%nat)then lineRecNameModel(lineRecordReader readers)s else
 if lineExprTest(locals s 11%nat)then lineRecExprModel(lineRecordReader readers)s else
 if lineLiteralTest(locals s 11%nat)then lineRecLiteralModel(lineQuotedReader readers)(lineStringReader readers)s else
 if lineDeclTest(locals s 11%nat)then lineRecDeclModel(lineDeclReader readers)s else
 if lineMetaTest(locals s 11%nat)then lineRecMetaModel(lineMetaReader readers)s else
 (Returned lineRecError,s).
Local Opaque word byte U W eqb.
Lemma line_index_test s:evalC lineRecIndexTest s=Ok(lineIndexTest(locals s 11%nat)).
Proof.
 unfold lineRecIndexTest,lineIndexTest;cbn[evalC evalE evalCmp bind].
 destruct(eqb(locals s 11%nat)(W 21));destruct(eqb(locals s 11%nat)(W 19));destruct(eqb(locals s 11%nat)(W 18));reflexivity.
Qed.
Lemma line_scalar_test s:evalC lineRecScalarTest s=Ok(lineScalarTest(locals s 11%nat)).
Proof.
 unfold lineRecScalarTest,lineScalarTest;cbn[evalC evalE evalCmp bind].
 destruct(eqb(locals s 11%nat)(W 7));destruct(eqb(locals s 11%nat)(W 55));destruct(eqb(locals s 11%nat)(W 59));destruct(eqb(locals s 11%nat)(W 46));reflexivity.
Qed.
Lemma line_pair_test s:evalC lineRecPairTest s=Ok(linePairTest(locals s 11%nat)).
Proof.
 unfold lineRecPairTest,linePairTest;cbn[evalC evalE evalCmp bind].
 destruct(eqb(locals s 11%nat)(W 32));destruct(eqb(locals s 11%nat)(W 20));reflexivity.
Qed.
Lemma line_name_test s:evalC lineRecNameTest s=Ok(lineNameTest(locals s 11%nat)).
Proof.
 unfold lineRecNameTest,lineNameTest;cbn[evalC evalE evalCmp bind].
 destruct(eqb(locals s 11%nat)(W 56));destruct(eqb(locals s 11%nat)(W 38));reflexivity.
Qed.
Lemma line_expr_test s:evalC lineRecExprTest s=Ok(lineExprTest(locals s 11%nat)).
Proof.
 unfold lineRecExprTest,lineExprTest;cbn[evalC evalE evalCmp bind].
 destruct(eqb(locals s 11%nat)(W 2));destruct(eqb(locals s 11%nat)(W 29));destruct(eqb(locals s 11%nat)(W 14));destruct(eqb(locals s 11%nat)(W 30));destruct(eqb(locals s 11%nat)(W 9));destruct(eqb(locals s 11%nat)(W 48));reflexivity.
Qed.
Lemma line_literal_test s:evalC lineRecLiteralTest s=Ok(lineLiteralTest(locals s 11%nat)).
Proof.
 unfold lineRecLiteralTest,lineLiteralTest;cbn[evalC evalE evalCmp bind].
 destruct(eqb(locals s 11%nat)(W 35));destruct(eqb(locals s 11%nat)(W 57));reflexivity.
Qed.
Lemma line_decl_test s:evalC lineRecDeclTest s=Ok(lineDeclTest(locals s 11%nat)).
Proof.
 unfold lineRecDeclTest,lineDeclTest;cbn[evalC evalE evalCmp bind].
 destruct(eqb(locals s 11%nat)(W 4));destruct(eqb(locals s 11%nat)(W 12));destruct(eqb(locals s 11%nat)(W 60));destruct(eqb(locals s 11%nat)(W 45));destruct(eqb(locals s 11%nat)(W 49));destruct(eqb(locals s 11%nat)(W 23));reflexivity.
Qed.
Lemma line_meta_test s:evalC lineRecMetaTest s=Ok(lineMetaTest(locals s 11%nat)).
Proof.
 unfold lineRecMetaTest,lineMetaTest;cbn[evalC evalE evalCmp bind].
 destruct(eqb(locals s 11%nat)(W 33));reflexivity.
Qed.
Theorem line_rec_dispatch p call readers s:LineRecCalls p call readers(heap s)->
 step p call lineRecDispatch s=Ok(lineRecDispatchModel readers s).
Proof.
 intro Calls;unfold lineRecDispatch,lineRecDispatchModel;cbn[step].
 rewrite line_index_test,line_scalar_test,line_pair_test,line_name_test,line_expr_test,line_literal_test,line_decl_test,line_meta_test;cbn[bind].
 destruct(lineIndexTest(locals s 11%nat));[eapply line_rec_index;exact(line_numeric _ _ _ _ Calls)|].
 destruct(lineScalarTest(locals s 11%nat));[eapply line_rec_scalar;exact(line_numeric _ _ _ _ Calls)|].
 destruct(linePairTest(locals s 11%nat));[eapply line_rec_pair;exact(line_structured _ _ _ _ Calls)|].
 destruct(lineNameTest(locals s 11%nat));[eapply line_rec_name;exact(line_structured _ _ _ _ Calls)|].
 destruct(lineExprTest(locals s 11%nat));[eapply line_rec_expr;exact(line_structured _ _ _ _ Calls)|].
 destruct(lineLiteralTest(locals s 11%nat));[eapply line_rec_literal;exact(line_literal _ _ _ _ Calls)|].
 destruct(lineDeclTest(locals s 11%nat));[eapply line_rec_decl;exact(line_declaration _ _ _ _ Calls)|].
 destruct(lineMetaTest(locals s 11%nat));[eapply line_rec_meta;exact(line_metadata _ _ _ _ Calls)|].
 apply line_rec_fail.
Qed.
End AguaLFrontLineRecDispatch.
Print Assumptions AguaLFrontLineRecDispatch.line_rec_dispatch.
