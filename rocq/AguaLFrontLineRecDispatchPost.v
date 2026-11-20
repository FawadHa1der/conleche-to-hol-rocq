(** All successful emitted dispatch branches advance past the member position.
    This is derived from their guards, including slot_nat's own progress check. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLFrontLineRecCode
 AguaLFrontLineRecNumeric AguaLFrontLineRecNumericBounds AguaLFrontLineRecStructured
 AguaLFrontLineRecExpression AguaLFrontLineRecLiteral AguaLFrontLineRecDeclaration
 AguaLFrontLineRecMeta AguaLFrontLineRecDispatch.
Import ListNotations X64Words X64CompilerBin AguaL AguaLFrontLineRecCode
 AguaLFrontLineRecNumeric AguaLFrontLineRecNumericBounds AguaLFrontLineRecStructured
 AguaLFrontLineRecExpression AguaLFrontLineRecLiteral AguaLFrontLineRecDeclaration
 AguaLFrontLineRecMeta AguaLFrontLineRecDispatch.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontLineRecDispatchPost.
Definition LineDispatchPost s out:=heap(snd out)=heap s /\
 match fst out with Normal=>U(locals s 10%nat)<U(locals(snd out)13%nat)
 |Returned values=>values=lineRecError|Broke=>False end.
Local Opaque word byte U W eqb.
Ltac finish_post:=repeat match goal with |-context[if ?test then _ else _]=>
 destruct test eqn:?;cbn[LineDispatchPost setLocs setLoc locals heap Nat.eqb hd tl fst snd]end;
 split;try reflexivity;try(apply Z.leb_gt;assumption).
Lemma line_index_post s:LineDispatchPost s(lineRecIndexModel s).
Proof.
 unfold lineRecIndexModel,lineIndexKind;cbn[LineDispatchPost];finish_post.
 all:match goal with H:eqb ?ending(W 0)=false|-_=>
 exact(proj1(slot_nat_interval _ _ _ H))end.
Qed.
Lemma line_scalar_post s:LineDispatchPost s(lineRecScalarModel s).
Proof.
 unfold lineRecScalarModel,lineScalarSaved,lineScalarExpr,lineScalarLevel;
 cbn[LineDispatchPost setLoc locals Nat.eqb];finish_post.
 all:match goal with H:eqb ?ending(W 0)=false|-_=>
 exact(proj1(slot_nat_interval _ _ _ H))end.
Qed.
Lemma line_pair_post list pair s:LineDispatchPost s(lineRecPairModel list pair s).
Proof. unfold lineRecPairModel,linePairSaved;cbn[LineDispatchPost];finish_post. Qed.
Lemma line_name_post record s:LineDispatchPost s(lineRecNameModel record s).
Proof. unfold lineRecNameModel,lineNameSaved;cbn[LineDispatchPost];finish_post. Qed.
Lemma line_expr_post record s:LineDispatchPost s(lineRecExprModel record s).
Proof. unfold lineRecExprModel,lineExprSaved,lineExprTag;cbn[LineDispatchPost];finish_post. Qed.
Lemma line_literal_post quoted string s:LineDispatchPost s(lineRecLiteralModel quoted string s).
Proof. unfold lineRecLiteralModel,lineLiteralSaved;cbn[LineDispatchPost];finish_post. Qed.
Lemma line_decl_post value s:LineDispatchPost s(lineRecDeclModel value s).
Proof. unfold lineRecDeclModel;cbn[LineDispatchPost];finish_post. Qed.
Lemma line_meta_post value s:LineDispatchPost s(lineRecMetaModel value s).
Proof. unfold lineRecMetaModel;cbn[LineDispatchPost];finish_post. Qed.
Theorem line_dispatch_post readers s:LineDispatchPost s(lineRecDispatchModel readers s).
Proof.
 unfold lineRecDispatchModel;destruct(lineIndexTest(locals s 11%nat));[apply line_index_post|].
 destruct(lineScalarTest(locals s 11%nat));[apply line_scalar_post|].
 destruct(linePairTest(locals s 11%nat));[apply line_pair_post|].
 destruct(lineNameTest(locals s 11%nat));[apply line_name_post|].
 destruct(lineExprTest(locals s 11%nat));[apply line_expr_post|].
 destruct(lineLiteralTest(locals s 11%nat));[apply line_literal_post|].
 destruct(lineDeclTest(locals s 11%nat));[apply line_decl_post|].
 destruct(lineMetaTest(locals s 11%nat));[apply line_meta_post|].
 split;reflexivity.
Qed.
End AguaLFrontLineRecDispatchPost.
Print Assumptions AguaLFrontLineRecDispatchPost.line_dispatch_post.
