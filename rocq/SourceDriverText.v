(** Shared source declaration labels and integer-only millisecond display.
    Basis repr spellings follow the pinned derived Repr instance; the five
    strings were also checked against the pinned source executable. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax ScanTypes ScanDecimalRender DisplayName.
Import ListNotations.
Unset Implicit Arguments.
Module SourceDriverText.
Definition text:=ScanTypes.bytes.
Definition msSecs ms:=ScanDecimalRender.digits(ms/1000)++text("."%string)++ScanDecimalRender.digits((ms mod 1000)/100).
Definition basisRepr k:=text(match k with
 |BasisEq=>"ConLeche.BasisKind.eqK"%string|BasisNat=>"ConLeche.BasisKind.natK"%string
 |BasisEmpty=>"ConLeche.BasisKind.emptyK"%string|BasisFalse=>"ConLeche.BasisKind.falseK"%string
 |BasisQuot=>"ConLeche.BasisKind.quotK"%string end).
Definition label d:=match d with
 |DeclDefn cv _ _=>text("def "%string)++DisplayName.render(cv_name cv)
 |DeclThm cv _=>text("theorem "%string)++DisplayName.render(cv_name cv)
 |DeclOpaque cv _=>text("opaque "%string)++DisplayName.render(cv_name cv)
 |DeclAxiom cv=>text("axiom "%string)++DisplayName.render(cv_name cv)
 |DeclInd block _=>text("inductive "%string)++DisplayName.render(match block with[]=>NAnon|ci::_=>ci_name ci end)
 |DeclBasis k=>text("basis block "%string)++basisRepr k
 |DeclQuot _ cv=>text("quot "%string)++DisplayName.render(cv_name cv)end.
Definition location(ds:list Declaration)i:=match nth_error ds i with
 |Some d=>text(" [at "%string)++label d++text(", fold position "%string)++ScanDecimalRender.digits i++text("]"%string)
 |None=>text(" [at fold position "%string)++ScanDecimalRender.digits i++text("]"%string)end.
Theorem fraction_bound ms:(ms mod 1000)/100<10.
Proof. apply Nat.Div0.div_lt_upper_bound;apply Nat.mod_upper_bound;lia. Qed.
Theorem selected ds i d:nth_error ds i=Some d->In d ds /\
 location ds i=text(" [at "%string)++label d++text(", fold position "%string)++ScanDecimalRender.digits i++text("]"%string).
Proof. intro Found;split;[eapply nth_error_In;exact Found|unfold location;rewrite Found;reflexivity]. Qed.
Theorem outside ds i:List.length ds<=i->
 location ds i=text(" [at fold position "%string)++ScanDecimalRender.digits i++text("]"%string).
Proof. intro Bound;unfold location;assert(nth_error ds i=None)by(apply nth_error_None;exact Bound);rewrite H;reflexivity. Qed.
End SourceDriverText.
Print Assumptions SourceDriverText.selected.
Print Assumptions SourceDriverText.fraction_bound.
