(** checkMain's exact preparation receipts. All counts and names come from
    the actual prepareD value; the original parsed count is kept separate. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat Sorting.Permutation micromega.Lia.
From ConLeche Require Import Syntax SourcePreparation SourceDriverText DisplayName ScanTypes ScanDecimalRender.
Import ListNotations.
Unset Implicit Arguments.
Module SourcePreparationOutput.
Module P:=SourcePreparation.
Definition text:=ScanTypes.bytes.
Fixpoint names(ns:list Name):list nat:=match ns with
 |[]=>[]|n::rest=>DisplayName.render n++match rest with []=>[]|_=>text(", "%string)++names rest end end.
Definition hoistedLine(prepared:P.Prepared):=text("con-leche: "%string)++
 ScanDecimalRender.digits(List.length(P.hoisted prepared))++
 text(" declarations hoisted ahead of the pinned Nat operations they ground: "%string)++names(P.hoisted prepared)++[10].
Definition hoisted(prepared:P.Prepared):=if 0<?List.length(P.hoisted prepared)then Some(hoistedLine prepared)else None.
Definition parsedLine(parsed:list Declaration)(prepared:P.Prepared)tParse t0:=
 text("con-leche: parse done: "%string)++ScanDecimalRender.digits(List.length(P.declarations prepared))++
 text(" fold records "%string)++[8212]++text(" the file's "%string)++ScanDecimalRender.digits(List.length parsed)++
 text(", "%string)++ScanDecimalRender.digits(P.synthesised prepared)++text(" built-in prelude records synthesised t="%string)++
 SourceDriverText.msSecs(tParse-t0)++text("s (parse "%string)++SourceDriverText.msSecs(tParse-t0)++text("s)"%string)++[10].
Definition parsed stride parsed prepared tParse t0:=if 0<?stride then Some(parsedLine parsed prepared tParse t0)else None.
Theorem count pre input:List.length(P.declarations(P.prepareD pre input))=
 List.length input+P.synthesised(P.prepareD pre input).
Proof.
 destruct(P.shape pre input)as[extra[Members[Order Synth]]].
 apply Permutation_length in Order;rewrite length_app in Order;rewrite Synth;exact Order.
Qed.
Theorem no_hoist prepared:hoisted prepared=None<->P.hoisted prepared=[].
Proof.
 unfold hoisted;destruct(P.hoisted prepared);cbn[List.length Nat.ltb];split;intro H;try reflexivity;discriminate.
Qed.
Theorem exact_counts pre input tParse t0:
 parsedLine input(P.prepareD pre input)tParse t0=
 text("con-leche: parse done: "%string)++ScanDecimalRender.digits(List.length input+P.synthesised(P.prepareD pre input))++
 text(" fold records "%string)++[8212]++text(" the file's "%string)++ScanDecimalRender.digits(List.length input)++
 text(", "%string)++ScanDecimalRender.digits(P.synthesised(P.prepareD pre input))++text(" built-in prelude records synthesised t="%string)++
 SourceDriverText.msSecs(tParse-t0)++text("s (parse "%string)++SourceDriverText.msSecs(tParse-t0)++text("s)"%string)++[10].
Proof. unfold parsedLine;rewrite count;reflexivity. Qed.
End SourcePreparationOutput.
Print Assumptions SourcePreparationOutput.exact_counts.
