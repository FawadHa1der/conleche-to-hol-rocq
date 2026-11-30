(** An accepted inductive declaration field preserves the actual validation
    parser's zero dispatch tag while advancing to the source endpoint. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words AguaL ScanTypes ScanCursorResult ScanCursorObject ScanCursorPayload ScanCursorIndDecl
 AguaLFrontLineRecDeclaration AguaLFrontLineRecDispatch AguaLFrontLineRecIteration
 AguaLFrontSourceMemberView AguaLFrontSourceLineState AguaLFrontSourceLineField AguaLFrontSourceLineFields
 AguaLFrontSourceLineDispatch AguaLFrontSourceLineDeclReaders AguaLFrontDeclCoreFields AguaLFrontDeclCoreSource AguaLFrontDeclRoutingPayload.
Import ListNotations X64Words AguaL ScanTypes ScanCursorResult ScanCursorObject
 AguaLFrontLineRecDeclaration AguaLFrontLineRecDispatch AguaLFrontLineRecIteration
 AguaLFrontSourceMemberView AguaLFrontSourceLineState AguaLFrontSourceLineField AguaLFrontSourceLineFields
 AguaLFrontSourceLineDispatch AguaLFrontSourceLineDeclReaders AguaLFrontDeclCoreFields AguaLFrontDeclCoreSource AguaLFrontDeclRoutingPayload.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveValidationField.
Lemma inductive_declaration_key:LineDeclarationKey kInductive .
Proof. cbv[LineDeclarationKey];intuition congruence. Qed.
Lemma inductive_validation_reader b i:
 lineDeclParse kInductive b i=mapResult LPDecl(ScanCursorIndDecl.scanIndDecl b i).
Proof. reflexivity. Qed.
Theorem inductive_validation_field b position index record ending:
 ScanCursorIndDecl.scanIndDecl b index=Success record ending->(position<ending)%nat->
 lineSourceField ScanCursorPayload.readers b position kInductive index 0 0 LPAbsent=
 LineSourceMore ending 0 0(LPDecl record).
Proof.
 intros Read Progress;rewrite line_declaration_field_shape by apply inductive_declaration_key.
 cbn[isAbsent negb];rewrite inductive_validation_reader,Read;cbn[mapResult].
 rewrite(proj2(Nat.ltb_lt position ending)Progress);reflexivity.
Qed.
Theorem inductive_validation_tag readers s position index q t:
 lineRecContinueModel readers(lineSourceMember s(MemberField position kInductive index))=(q,t)->
 locals t 4%nat=locals s 4%nat.
Proof.
 unfold lineRecContinueModel;rewrite line_dispatch_source_key.
 cbn[lineKeyModel];unfold lineRecDeclModel;
 repeat match goal with|-context[if ?test then _ else _]=>destruct test end;
 cbn[setLoc locals Nat.eqb];intro Run;injection Run as Flow State;subst q t;reflexivity.
Qed.
End AguaLFrontInductiveValidationField.
Print Assumptions AguaLFrontInductiveValidationField.inductive_validation_tag.
