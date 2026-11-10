(** Every source ROM byte occurs in its actual emitted initialization word,
    including the short, zero-padded final block. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Arith.Compare_dec micromega.Lia.
From ConLeche Require Import X64Words X64Memory AguaLAbiStores AguaLAbiRomWord.
Import ListNotations X64Words X64Memory AguaLAbiStores AguaLAbiRomWord.
Open Scope nat_scope.
Set Implicit Arguments.
Module AguaLAbiRomValues.
Definition RomEncoding bs values := forall i b,nth_error bs i=Some b ->
  exists j k w,nth_error values j=Some (SetupImm w) /\ k<8 /\ i=8*j+k /\ byteAt k (U w)=b.
Lemma one_word_encoding bs : List.length bs<=8 -> RomEncoding bs [SetupImm (romWord bs)].
Proof.
  intros Size i b At; exists 0,i,(romWord bs); repeat split; try reflexivity.
  - assert (Bound:i<List.length bs) by (apply nth_error_Some; rewrite At; discriminate); lia.
  - apply rom_word_byte; assumption.
Qed.
Lemma rom_encoding_cons block bs values : List.length block=8 -> RomEncoding bs values ->
  RomEncoding (block++bs) (SetupImm (romWord block)::values).
Proof.
  intros Size Tail i b At; destruct (lt_dec i 8) as [First|Rest].
  - rewrite nth_error_app1 in At by lia; exists 0,i,(romWord block); repeat split; try reflexivity; try exact First.
    apply rom_word_byte; [lia|exact At].
  - rewrite nth_error_app2 in At by lia; rewrite Size in At.
    destruct (Tail (i-8) b At) as [j [k [w [Word [Byte [Index Value]]]]]].
    exists (Datatypes.S j),k,w; repeat split; try exact Word; try exact Byte; try exact Value; lia.
Qed.
Theorem rom_values_encoding : forall bs,RomEncoding bs (romVals bs).
Proof.
  fix IH 1; intros [|a bs]; [intros i b At; destruct i; discriminate|].
  destruct bs as [|b bs]; [apply one_word_encoding; cbn [List.length]; lia|].
  destruct bs as [|c bs]; [apply one_word_encoding; cbn [List.length]; lia|].
  destruct bs as [|d bs]; [apply one_word_encoding; cbn [List.length]; lia|].
  destruct bs as [|e bs]; [apply one_word_encoding; cbn [List.length]; lia|].
  destruct bs as [|f bs]; [apply one_word_encoding; cbn [List.length]; lia|].
  destruct bs as [|g bs]; [apply one_word_encoding; cbn [List.length]; lia|].
  destruct bs as [|h bs]; [apply one_word_encoding; cbn [List.length]; lia|].
  change (RomEncoding ([a;b;c;d;e;f;g;h]++bs) (SetupImm (romWord [a;b;c;d;e;f;g;h])::romVals bs)).
  apply rom_encoding_cons; [reflexivity|apply IH].
Qed.
Print Assumptions rom_values_encoding.
End AguaLAbiRomValues.
