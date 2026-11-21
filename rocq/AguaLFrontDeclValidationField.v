(** An accepted ordinary declaration field preserves the actual validation
    parser's zero dispatch tag while advancing to the source endpoint. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words AguaL ScanTypes ScanCursorResult ScanCursorObject ScanCursorPayload
 AguaLFrontLineRecDeclaration AguaLFrontLineRecDispatch AguaLFrontLineRecIteration
 AguaLFrontSourceMemberView AguaLFrontSourceLineState AguaLFrontSourceLineField AguaLFrontSourceLineFields
 AguaLFrontSourceLineDispatch AguaLFrontSourceLineDeclReaders AguaLFrontDeclCoreFields AguaLFrontDeclCoreSource AguaLFrontDeclRoutingPayload.
Import ListNotations X64Words AguaL ScanTypes ScanCursorResult ScanCursorObject
 AguaLFrontLineRecDeclaration AguaLFrontLineRecDispatch AguaLFrontLineRecIteration
 AguaLFrontSourceMemberView AguaLFrontSourceLineState AguaLFrontSourceLineField AguaLFrontSourceLineFields
 AguaLFrontSourceLineDispatch AguaLFrontSourceLineDeclReaders AguaLFrontDeclCoreFields AguaLFrontDeclCoreSource AguaLFrontDeclRoutingPayload.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontDeclValidationField.
Lemma ordinary_declaration_key kind:LineDeclarationKey(ordinaryKey kind).
Proof. destruct kind;cbv[ordinaryKey LineDeclarationKey];intuition congruence. Qed.
Lemma ordinary_validation_reader kind b i:
 lineDeclParse(ordinaryKey kind)b i=mapResult LPDecl(ordinaryReader kind b i).
Proof. destruct kind;reflexivity. Qed.
Theorem ordinary_validation_field kind b position index record ending:
 ordinaryReader kind b index=Success record ending->(position<ending)%nat->
 lineSourceField ScanCursorPayload.readers b position(ordinaryKey kind)index 0 0 LPAbsent=
 LineSourceMore ending 0 0(LPDecl record).
Proof.
 intros Read Progress;rewrite line_declaration_field_shape by apply ordinary_declaration_key.
 cbn[isAbsent negb];rewrite ordinary_validation_reader,Read;cbn[mapResult].
 rewrite(proj2(Nat.ltb_lt position ending)Progress);reflexivity.
Qed.
Theorem ordinary_validation_tag readers kind s position index q t:
 lineRecContinueModel readers(lineSourceMember s(MemberField position(ordinaryKey kind)index))=(q,t)->
 locals t 4%nat=locals s 4%nat.
Proof.
 unfold lineRecContinueModel;rewrite line_dispatch_source_key.
 destruct kind;cbn[ordinaryKey lineKeyModel];unfold lineRecDeclModel;
 repeat match goal with|-context[if ?test then _ else _]=>destruct test end;
 cbn[setLoc locals Nat.eqb];intro Run;injection Run as Flow State;subst q t;reflexivity.
Qed.
End AguaLFrontDeclValidationField.
Print Assumptions AguaLFrontDeclValidationField.ordinary_validation_tag.
