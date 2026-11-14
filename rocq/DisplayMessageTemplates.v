(** Exact source diagnostic templates over the checked String operations. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool.
From ConLeche Require Import ExportC ExportDiagnosticRender ExportErrorData DisplayMessage.
Unset Implicit Arguments.
Module DisplayMessageTemplates.
Definition text:=DisplayMessage.Text.
Definition number:=DisplayMessage.Number.
Definition name:=DisplayMessage.Name.
Definition quoted:=DisplayMessage.Quoted.
Local Infix "++" := DisplayMessage.Append (at level 60,right associativity).
Definition boolean(b:bool):=if b then text("true"%string)else text("false"%string).
Definition tableUndefined t:=match t with
 |ExportC.Names=>text("name"%string)|ExportC.Levels=>text("level"%string)|ExportC.Expressions=>text("expr"%string)end.
Definition tableRebound t:=match t with
 |ExportC.Names=>text("name"%string)|ExportC.Levels=>text("level"%string)|ExportC.Expressions=>text("expression"%string)end.
Definition parseError e:option DisplayMessage.Term:=match e with
 |ExportC.Undefined t i=>Some(text("undefined "%string)++tableUndefined t++text(" index "%string)++number i)
 |ExportC.Rebound t i=>Some(tableRebound t++text(" index "%string)++number i++text(" is already bound"%string))
 |ExportC.UnknownQuotient k=>Some(text("unknown quotient kind "%string)++quoted k)
 |ExportC.InvalidStringLiteral=>None end.
Definition declined e:=match e with
 |ExportC.UnsafeAxiom=>text("unsafe axiom"%string)
 |ExportC.UnsafeOpaque=>text("unsafe opaque declaration"%string)
 |ExportC.UnsafeInductive=>text("unsafe inductive declaration"%string)
 |ExportC.DefinitionSafety s=>text("definition with safety "%string)++quoted s
 |ExportC.DisagreeingParameters=>text("inductive block whose type records disagree on numParams"%string)end.
Definition invalid e:=match e with
 |ExportC.DuplicateConstructor=>text("duplicate constructor name in an inductive type's ctors"%string)
 |ExportC.ConstructorCount listed records=>text("the inductive block lists "%string)++number listed++text(" constructors and carries "%string)++number records++text(" constructor records"%string)
 |ExportC.MissingConstructor n=>text("No such constructor "%string)++name n
 |ExportC.ConstructorIndex n owner actual expected=>text("constructor "%string)++name n++text(" declares cidx "%string)++number actual++text("; it is constructor "%string)++number expected++text(" of "%string)++name owner
 |ExportC.ConstructorOwner n actual expected=>text("constructor "%string)++name n++text(" declares induct "%string)++name actual++text("; it is a constructor of "%string)++name expected
 |ExportC.ConstructorFields n fields params telescope=>text("constructor "%string)++name n++text(" declares "%string)++number fields++text(" fields at "%string)++number params++text(" parameters; its type has "%string)++number telescope++text(" binders"%string)
 |ExportC.RecursorParameters n actual expected=>text("recursor "%string)++name n++text(" declares "%string)++number actual++text(" parameters; the block declares "%string)++number expected
 |ExportC.RecursorMotives n actual expected=>text("recursor "%string)++name n++text(" declares "%string)++number actual++text(" motives; the block has "%string)++number expected++text(" inductive types"%string)
 |ExportC.RecursorMinors n actual expected=>text("recursor "%string)++name n++text(" declares "%string)++number actual++text(" minor premises; the block has "%string)++number expected++text(" constructors"%string)
 |ExportC.RecursorK n actual expected=>text("recursor "%string)++name n++text(" declares k := "%string)++boolean actual++text("; the generated recursor of this block is"%string)++(if expected then text(EmptyString)else text(" not"%string))++text(" K-like"%string)
 |ExportC.RecursorIndices n owner actual expected params=>text("recursor "%string)++name n++text(" declares "%string)++number actual++text(" indices; "%string)++name owner++text(" has "%string)++number expected++text(" at "%string)++number params++text(" parameters"%string)end.

Lemma boolean_characters b:DisplayMessage.characters(boolean b)=ExportDiagnosticRender.boolean b.
Proof. destruct b;reflexivity. Qed.
Lemma table_undefined t:DisplayMessage.characters(tableUndefined t)=ExportDiagnosticRender.tableUndefined t.
Proof. destruct t;reflexivity. Qed.
Lemma table_rebound t:DisplayMessage.characters(tableRebound t)=ExportDiagnosticRender.tableRebound t.
Proof. destruct t;reflexivity. Qed.
Theorem parse_characters e:option_map DisplayMessage.characters(parseError e)=ExportDiagnosticRender.parseError e.
Proof. destruct e as[k i|k i|s|];try destruct k;reflexivity. Qed.
Theorem declined_characters e:DisplayMessage.characters(declined e)=ExportDiagnosticRender.declined e.
Proof. destruct e;reflexivity. Qed.
Theorem invalid_characters e:DisplayMessage.characters(invalid e)=ExportDiagnosticRender.invalid e.
Proof.
 destruct e;cbn[invalid ExportDiagnosticRender.invalid DisplayMessage.characters];try reflexivity.
 rewrite boolean_characters;destruct expected;reflexivity.
Qed.
Theorem parse_valid e t:ExportErrorData.parse e->parseError e=Some t->DisplayMessage.Valid t.
Proof.
 destruct e as[k i|k i|s|];try destruct k;cbn[ExportErrorData.parse parseError];intros V E;try contradiction;
 inversion E;subst t;cbn[text number name quoted DisplayMessage.Valid tableUndefined tableRebound];intuition.
Qed.
Theorem declined_valid e:ExportErrorData.declined e->DisplayMessage.Valid(declined e).
Proof. destruct e;cbn[ExportErrorData.declined declined text quoted DisplayMessage.Valid];intuition. Qed.
Theorem invalid_valid e:ExportErrorData.invalid e->DisplayMessage.Valid(invalid e).
Proof.
 destruct e;cbn[ExportErrorData.invalid invalid text number name quoted DisplayMessage.Valid];try(intuition;fail).
 destruct actual,expected;cbn[boolean text DisplayMessage.Valid];intuition.
Qed.
End DisplayMessageTemplates.
Print Assumptions DisplayMessageTemplates.invalid_characters.
Print Assumptions DisplayMessageTemplates.invalid_valid.
