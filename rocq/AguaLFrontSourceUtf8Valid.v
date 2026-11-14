(** Complete actual utf8_valid invocation against source UTF8 validation.
    Both function bodies are fixed by exact program lookup. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLFrontInputSlice AguaLFrontUtf8CharCode
  AguaLFrontUtf8ValidCode AguaLFrontUtf8ValidTail AguaLFrontUtf8ValidExecution
  AguaLFrontSourceUtf8ValidModel Scan.
Import ListNotations X64Words AguaL AguaLFrontInputSlice AguaLFrontUtf8CharCode
  AguaLFrontUtf8ValidCode AguaLFrontUtf8ValidTail AguaLFrontUtf8ValidExecution AguaLFrontSourceUtf8ValidModel.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontSourceUtf8Valid.
Theorem utf8_valid_source_invoke p fuel name charName state index ending values final :
  lookup p name=Some(exactUtf8Valid asciiClasses charName) -> lookup p charName=Some exactUtf8Char ->
  U ending<=Z.of_nat(List.length(bytes(heap state)243)) -> U ending+4<wordModulus ->
  invoke p(exec p fuel)name[index;ending]state=Ok(values,final) ->
  values=[if Scan.validUTF8(frontRemaining(heap state)ending index)then W 1 else W 0] /\ final=state.
Proof.
  intros Lookup Char End Room Run.
  destruct(utf8_valid_invoke p fuel asciiClasses name charName state index ending values final
    Lookup(utf8_char_contract p charName Char)Run)as[value[Values[Final Model]]].
  rewrite(utf8_valid_source_model fuel(heap state)index ending value End Room Model)in Values;auto.
Qed.
Print Assumptions utf8_valid_source_invoke.
End AguaLFrontSourceUtf8Valid.
