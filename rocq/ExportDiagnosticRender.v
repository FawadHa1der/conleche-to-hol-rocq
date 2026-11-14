(** Concrete source frontend messages, retaining its three failure classes.
    The port-only invalid-string fallback has no upstream message and is
    explicitly left unrendered until scanner validity rules it out. *)
From Stdlib Require Import Strings.String Lists.List Bool.Bool.
From ConLeche Require Import Frontend Scan ScanTypes ExportC ExportLocated ScanDecimalRender ScanErrorRender DisplayEscape DisplayName.
Import ListNotations.
Open Scope list_scope.
Unset Implicit Arguments.
Module ExportDiagnosticRender.
Definition text:=ScanTypes.bytes.
Definition number:=ScanDecimalRender.digits.
Definition name:=DisplayName.render.
Definition quoted b:=DisplayEscape.str(DisplayName.characters b).
Definition boolean(b:bool):=if b then text("true"%string)else text("false"%string).
Definition tableUndefined t:=match t with
 |ExportC.Names=>text("name"%string)|ExportC.Levels=>text("level"%string)|ExportC.Expressions=>text("expr"%string)end.
Definition tableRebound t:=match t with
 |ExportC.Names=>text("name"%string)|ExportC.Levels=>text("level"%string)|ExportC.Expressions=>text("expression"%string)end.
Definition parseError e:option(list nat):=match e with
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
 |ExportC.RecursorK n actual expected=>text("recursor "%string)++name n++text(" declares k := "%string)++boolean actual++text("; the generated recursor of this block is"%string)++(if expected then[]else text(" not"%string))++text(" K-like"%string)
 |ExportC.RecursorIndices n owner actual expected params=>text("recursor "%string)++name n++text(" declares "%string)++number actual++text(" indices; "%string)++name owner++text(" has "%string)++number expected++text(" at "%string)++number params++text(" parameters"%string)end.
Record Diagnostic:=mkDiagnostic{class:ExportLocated.Verdict;message:list nat;line:nat}.
Definition render e:option Diagnostic:=match e with
 |ExportLocated.SizeFailure=>Some(mkDiagnostic ExportLocated.Declined
   (text("an input of "%string)++number ExportLocated.addressSpace++text(" bytes or more"%string))0)
 |ExportLocated.Located n col reason=>match reason with
   |ExportC.ParseFailure p=>option_map(fun msg=>mkDiagnostic ExportLocated.Internal msg n)(parseError p)
   |ExportC.Invalid p=>Some(mkDiagnostic ExportLocated.Invalid(invalid p)n)
   |ExportC.Declined p=>Some(mkDiagnostic ExportLocated.Declined(declined p)n)
   |ExportC.ScanFailure tag _=>match col with
      |Some offset=>Some(mkDiagnostic ExportLocated.Internal(ScanErrorRender.render tag offset)n)
      |None=>None end end end.
Definition showError d:=
 (match class d with
 |ExportLocated.Internal=>text("internal error: "%string)
 |ExportLocated.Invalid=>text("invalid: "%string)
 |ExportLocated.Declined=>text("not implemented yet: "%string)end)++message d.
Definition renderedLine st n input:=match ExportLocated.line st n input with
 |inl e=>option_map(@inl Diagnostic Frontend.StateD)(render e)
 |inr next=>Some(inr next)end.
Theorem scanned_error st n input tag rest:Scan.scanRecord input=ScanTypes.err tag rest->
 renderedLine st n input=Some(inl(mkDiagnostic ExportLocated.Internal
   (ScanErrorRender.render tag(List.length input-List.length rest))n)).
Proof.
 intro H;unfold renderedLine,ExportLocated.line;rewrite H;reflexivity.
Qed.
Local Opaque number text quoted invalid declined ScanErrorRender.render ExportLocated.addressSpace.
Theorem classification e d:render e=Some d->class d=ExportLocated.classification e.
Proof.
 destruct e as[n col reason|];[destruct reason as[p|p|p|tag rest]|];cbn[render ExportLocated.classification];intro H.
 - destruct(parseError p);inversion H;reflexivity.
 - inversion H;reflexivity.
 - inversion H;reflexivity.
 - destruct col;inversion H;reflexivity.
 - inversion H;reflexivity.
Qed.
Theorem line_number e d:render e=Some d->line d=ExportLocated.position e.
Proof.
 destruct e as[n col reason|];[destruct reason as[p|p|p|tag rest]|];cbn[render ExportLocated.position];intro H.
 - destruct(parseError p);inversion H;reflexivity.
 - inversion H;reflexivity.
 - inversion H;reflexivity.
 - destruct col;inversion H;reflexivity.
 - inversion H;reflexivity.
Qed.
End ExportDiagnosticRender.
Print Assumptions ExportDiagnosticRender.classification.
Print Assumptions ExportDiagnosticRender.line_number.
Print Assumptions ExportDiagnosticRender.scanned_error.
