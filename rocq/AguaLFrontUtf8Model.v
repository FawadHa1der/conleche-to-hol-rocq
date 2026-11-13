(** Word-exact UTF-8 bytes and pool updates of the real emitter.  This
    mirrors encW/wrs/u8PutW; all intermediate writes retain machine wrapping. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64CompilerBin AguaL.
Import ListNotations X64Words X64CompilerBin AguaL.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontUtf8Model.
Definition utf8TailWord cp shift := add (W 128)
  (evalBin BAnd (if Z.eqb shift 0 then cp else evalBin BShr cp (W shift)) (W 63)).
Definition utf8LeadWord cp prefix shift := add (W prefix) (evalBin BShr cp (W shift)).
Definition utf8Words cp :=
  if U cp <? U(W 128) then [cp]
  else if U cp <? U(W 2048) then [utf8LeadWord cp 192 6;utf8TailWord cp 0]
  else if U cp <? U(W 65536) then [utf8LeadWord cp 224 12;utf8TailWord cp 6;utf8TailWord cp 0]
  else [utf8LeadWord cp 240 18;utf8TailWord cp 12;utf8TailWord cp 6;utf8TailWord cp 0].
Fixpoint utf8Writes m tier q base (xs:list word) := match xs with
  | []=>m
  | x::rest=>utf8Writes (set64 m (tierA 0 tier) (sub q base) x) tier (add q (W 1)) base rest
  end.
Definition utf8PutModel m top k cp :=
  let tier:=evalBin BShr top (W 40) in
  let base:=evalBin BShl tier (W 40) in
  let q:=add top k in
  let xs:=utf8Words cp in
  let last:=sub (add q (W(Z.of_nat(List.length xs)-1))) base in
  if U(len64 m (tierA 0 tier)) <=? U last then None
  else Some(add k (W(Z.of_nat(List.length xs))),utf8Writes m tier q base xs).
Theorem utf8_words_length cp : (1<=List.length(utf8Words cp)<=4)%nat.
Proof. unfold utf8Words;repeat destruct (_ <? _);cbn;auto. Qed.
End AguaLFrontUtf8Model.
