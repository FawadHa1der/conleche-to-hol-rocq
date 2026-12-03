(** Source-only draft: exact valid-UTF8 name components and their lossless
    UInt64 representation. The strict decoder converse supplies validity of
    the original bytes, not a normalized replacement. Table invariants cover
    both complete node arrays, including scratch rows while scratch is closed.
    No String.hash/mixHash realization or physical FNV equality is assumed. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import Syntax Scan ScanUtf8Encode ScanUtf8Roundtrip
 ScanUtf8DecodeEncode StringStorage X64Words AguaLArenaHandle AguaLArenaTable
 AguaLArenaTypedNameLevelStore AguaLArenaTypedNameDenotation AguaLArenaTypedNameRank
 AguaLArenaTypedNameOperations AguaLArenaTypedNameInternTables
 AguaLArenaTypedNameInternAppend AguaLArenaTypedNameIntern.
Import ListNotations X64Words AguaLArenaHandle AguaLArenaTable
 AguaLArenaTypedNameLevelStore AguaLArenaTypedNameDenotation AguaLArenaTypedNameRank
 AguaLArenaTypedNameOperations AguaLArenaTypedNameInternTables
 AguaLArenaTypedNameInternAppend AguaLArenaTypedNameIntern.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaTypedNameStringBytes.

Theorem source_name_bytes_valid bytes :
 SourceNameBytes bytes <-> StringStorage.Valid bytes.
Proof. reflexivity. Qed.

Theorem source_name_bytes_valid_utf8 bytes :
 SourceNameBytes bytes <-> Scan.validUTF8 bytes=true.
Proof. rewrite source_name_bytes_valid; symmetry;apply ScanUtf8DecodeEncode.valid_iff. Qed.

Theorem decoded_source_name_bytes bytes scalars :
 Scan.decodeUTF8 bytes=Some scalars ->
 SourceNameBytes bytes /\ ScanUtf8Encode.encodeList scalars=bytes.
Proof.
 intro Run;split.
 - exists scalars;apply(proj1(ScanUtf8DecodeEncode.decoded_iff bytes scalars));exact Run.
 - exact(ScanUtf8DecodeEncode.decoded bytes scalars Run).
Qed.

Theorem valid_string_byte_bounds bytes : StringStorage.Valid bytes ->
 Forall(fun b=>(b<256)%nat)bytes.
Proof. intros[scalars[Valid ->]];apply StringStorage.bytes. Qed.

Definition nameStringWords (bytes:list nat) : list word :=
 map(fun b=>W(Z.of_nat b))bytes.
Definition nameStringWordBytes (ws:list word) : list nat :=
 map(fun w=>Z.to_nat(U w))ws.

Local Opaque word U W.
Lemma string_byte_word_roundtrip b : (b<256)%nat ->
 Z.to_nat(U(W(Z.of_nat b)))=b.
Proof.
 intro Bound;rewrite U_W,Z.mod_small.
 - apply Nat2Z.id.
 - unfold wordModulus;lia.
Qed.

Theorem valid_string_words_roundtrip bytes : StringStorage.Valid bytes ->
 nameStringWordBytes(nameStringWords bytes)=bytes.
Proof.
 intro Valid;pose proof(valid_string_byte_bounds bytes Valid)as Bounds;clear Valid.
 unfold nameStringWordBytes,nameStringWords;rewrite map_map.
 induction Bounds as[|b bs Bound Bounds IH];cbn[map];[reflexivity|].
 rewrite(string_byte_word_roundtrip b Bound),IH;reflexivity.
Qed.

Theorem valid_string_words_injective left right :
 StringStorage.Valid left -> StringStorage.Valid right ->
 (nameStringWords left=nameStringWords right <-> left=right).
Proof.
 intros Left Right;split.
 - intro Same;apply(f_equal nameStringWordBytes)in Same.
   rewrite(valid_string_words_roundtrip left Left),
    (valid_string_words_roundtrip right Right)in Same;exact Same.
 - intro Same;subst right;reflexivity.
Qed.

(** Equality is equality of the exact encoded byte lists, as in pinned
    Prelude String equality. Valid scalar encodings therefore remain
    distinguishable even after each byte is stored in a UInt64 word. *)
Theorem encoded_string_words_equality left right :
 Forall ScanUtf8Roundtrip.Scalar left -> Forall ScanUtf8Roundtrip.Scalar right ->
 (nameStringWords(ScanUtf8Encode.encodeList left)=
  nameStringWords(ScanUtf8Encode.encodeList right) <-> left=right).
Proof.
 intros Left Right;split.
 - intro Same;apply(StringStorage.encoding_injective left right Left Right).
   apply(proj1(valid_string_words_injective
    (ScanUtf8Encode.encodeList left)(ScanUtf8Encode.encodeList right)
    (StringStorage.ofList left Left)(StringStorage.ofList right Right)));exact Same.
 - intro Same;subst right;reflexivity.
Qed.

Definition NTableStringsValid (tb:NTables) : Prop :=
 forall i parent payload,nth_error(nodes(nStrs tb))i=Some(parent,payload) ->
 StringStorage.Valid payload.
Definition NStoreStringsValid (st:NStore) : Prop :=
 NTableStringsValid(nPers st) /\ NTableStringsValid(nScr st).
Definition NViewStringsValid (v:NNodeView) : Prop := match v with
 | NAnonymous=>True | NString _ bytes=>StringStorage.Valid bytes | NNumber _ _=>True end.

Theorem n_table_strings_valid_empty : NTableStringsValid nTablesEmpty.
Proof.
 intros i parent payload Row;change(nth_error [] i=Some(parent,payload))in Row.
 rewrite nth_error_nil in Row;discriminate.
Qed.
Theorem n_store_strings_valid_empty : NStoreStringsValid nStoreEmpty.
Proof. split;apply n_table_strings_valid_empty. Qed.

Theorem n_table_push_strings_valid tb v d h :
 NTableStringsValid tb -> NViewStringsValid v ->
 NTableStringsValid(nTablePush tb v d h).
Proof.
 intros Before Query;destruct v as[|parent payload|parent number].
 - exact Before.
 - intros i p bytes Row.
   change(nth_error(nodes(nStrs tb)++[(parent,payload)])i=Some(p,bytes))in Row.
   rewrite n_nth_error_append_one in Row.
   destruct(Nat.eqb i(List.length(nodes(nStrs tb)))).
   + injection Row as Parent Bytes;subst p bytes;exact Query.
   + exact(Before i p bytes Row).
 - exact Before.
Qed.

Theorem n_tables_push_strings_valid tb v d tier :
 NTableStringsValid tb -> NViewStringsValid v ->
 NTableStringsValid(fst(nTablesPush tb v d tier)).
Proof. intros Before Query;apply n_table_push_strings_valid;assumption. Qed.

Theorem n_append_strings_valid hashes st v :
 NStoreStringsValid st -> NViewStringsValid v ->
 NStoreStringsValid(nStoreAppend hashes st v).
Proof.
 intros[Persistent Scratch]Query;unfold NStoreStringsValid.
 cbn[nStoreAppend nPers nScr];destruct(nScratchOn st);split;
 try assumption;apply n_table_push_strings_valid;assumption.
Qed.

Theorem n_reset_strings_valid st on : NStoreStringsValid st ->
 NStoreStringsValid(nResetScratch st on).
Proof. intros[Persistent Scratch];split;[exact Persistent|apply n_table_strings_valid_empty]. Qed.
Theorem n_enable_strings_valid st : NStoreStringsValid st ->
 NStoreStringsValid(nEnableScratch st).
Proof. exact(n_reset_strings_valid st true). Qed.
Theorem n_drop_strings_valid st : NStoreStringsValid st ->
 NStoreStringsValid(nDropScratch st).
Proof. exact(n_reset_strings_valid st false). Qed.

Theorem n_intern_strings_valid hashes st v :
 NStoreStringsValid st -> NViewStringsValid v ->
 NStoreStringsValid(fst(nStoreIntern hashes st v)).
Proof.
 intros Before Query;rewrite n_intern_find_equation.
 destruct(nStoreFind st v);cbn[fst];[exact Before|].
 exact(n_append_strings_valid hashes st v Before Query).
Qed.

Theorem n_checked_strings_valid hashes st v h final :
 NStoreStringsValid st -> NViewStringsValid v ->
 nStoreInternChecked hashes st v=Some(h,final) -> NStoreStringsValid final.
Proof.
 intros Before Query Run;destruct(n_checked_result hashes st v h final Run)as[Intern Capacity].
 pose proof(n_intern_strings_valid hashes st v Before Query)as After.
 rewrite Intern in After;exact After.
Qed.

Lemma n_table_string_valid tb h parent payload : NTableStringsValid tb ->
 nTableGet tb h=Some(NString parent payload) -> StringStorage.Valid payload.
Proof.
 intro Valid;unfold nTableGet;destruct(tag h=?0).
 - destruct(nth_error(nodes(nAnons tb))(Z.to_nat(index h)));discriminate.
 - destruct(tag h=?1).
   + destruct(nth_error(nodes(nStrs tb))(Z.to_nat(index h)))as[[p bytes]|]eqn:Row;[|discriminate].
     cbn[option_map fst snd];intro View;inversion View;subst.
     eapply Valid;exact Row.
   + destruct(tag h=?2);[|discriminate].
     destruct(nth_error(nodes(nNums tb))(Z.to_nat(index h)))as[[p number]|];discriminate.
Qed.
Theorem n_store_string_valid st h parent payload : NStoreStringsValid st ->
 nStoreView st h=Some(NString parent payload) -> StringStorage.Valid payload.
Proof.
 intros[Persistent Scratch];unfold nStoreView;destruct(persistent h).
 - apply n_table_string_valid;exact Persistent.
 - destruct(nScratchOn st);[apply n_table_string_valid;exact Scratch|discriminate].
Qed.

Fixpoint SourceNameStringsValid (name:Syntax.Name) : Prop := match name with
 | Syntax.NAnon=>True
 | Syntax.NStr parent payload=>SourceNameStringsValid parent /\ StringStorage.Valid payload
 | Syntax.NNum parent _=>SourceNameStringsValid parent end.

Theorem n_denote_aux_strings_valid st fuel h name : NStoreStringsValid st ->
 nDenoteAux st fuel h=Some name -> SourceNameStringsValid name.
Proof.
 intro Valid;revert h name;induction fuel as[|fuel IH];intros h name Read;[discriminate|].
 cbn[nDenoteAux]in Read;destruct(nStoreView st h)as[v|]eqn:View;[|discriminate].
 destruct v as[|parent payload|parent number].
 - injection Read as Same;subst name;exact I.
 - destruct(nDenoteAux st fuel parent)as[p|]eqn:Parent;[|discriminate].
   cbn[option_map]in Read;injection Read as Same;subst name;split.
   + exact(IH parent p Parent).
   + exact(n_store_string_valid st h parent payload Valid View).
 - destruct(nDenoteAux st fuel parent)as[p|]eqn:Parent;[|discriminate].
   cbn[option_map]in Read;injection Read as Same;subst name;exact(IH parent p Parent).
Qed.

Theorem n_denote_strings_valid st h name : NStoreStringsValid st ->
 nDenote st h=Some name -> SourceNameStringsValid name.
Proof. unfold nDenote;apply n_denote_aux_strings_valid. Qed.

End AguaLArenaTypedNameStringBytes.
Print Assumptions AguaLArenaTypedNameStringBytes.source_name_bytes_valid_utf8.
Print Assumptions AguaLArenaTypedNameStringBytes.valid_string_words_injective.
Print Assumptions AguaLArenaTypedNameStringBytes.encoded_string_words_equality.
Print Assumptions AguaLArenaTypedNameStringBytes.n_checked_strings_valid.
Print Assumptions AguaLArenaTypedNameStringBytes.n_denote_strings_valid.
