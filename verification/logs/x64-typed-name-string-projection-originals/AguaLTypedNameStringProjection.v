(** Exact string-name table projection. The parent handle is encoded and
    the UTF-8 byte list is retained literally, so key equality commutes
    without a global Nat-to-word injectivity assumption. Nodes, all cons
    entries, and the complete derived-word column are retained.

    These are value-semantic equations for the pinned Tbl/NTables/NStore
    operations. Fresh-handle equations state the real narrow-index bound;
    they do not assume successful allocation or manufacture capacity.
    The derived source hash is not identified with the physical FNV slot
    fingerprint. Actual byte validity and slice lifetimes are separate. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaLArenaHandle AguaLArenaHandleWords
 AguaLArenaSchema AguaLArenaSchemas AguaLArenaTable AguaLArenaTableMap
 AguaLArenaNameGraph AguaLArenaNameGraphAppend AguaLArenaTypedNameLevelStore
 AguaLArenaTypedNameOperations AguaLArenaTypedNameProjection
 AguaLArenaTypedNameInternTables AguaLArenaTypedNameInternAppend
 AguaLArenaTypedInternProjection.
Import ListNotations X64Words AguaLArenaHandle AguaLArenaHandleWords
 AguaLArenaSchema AguaLArenaSchemas AguaLArenaTable AguaLArenaTableMap
 AguaLArenaNameGraph AguaLArenaNameGraphAppend AguaLArenaTypedNameLevelStore
 AguaLArenaTypedNameOperations AguaLArenaTypedNameProjection
 AguaLArenaTypedNameInternTables AguaLArenaTypedNameInternAppend
 AguaLArenaTypedInternProjection.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLTypedNameStringProjection.

Theorem string_entries_find_projection key xs :
 findEntry nameStrEq(nameStrWords key)
  (mapEntries(handle NameKind*list nat)(word*list nat)(handle NameKind)nameStrWords xs)=
 findEntry nStringKeyEq key xs.
Proof. apply map_entries_find;exact encoded_name_string_equality. Qed.

Theorem string_entries_filter_projection key xs :
 mapEntries(handle NameKind*list nat)(word*list nat)(handle NameKind)nameStrWords
  (filter(fun entry=>negb(nStringKeyEq(fst entry)key))xs)=
 filter(fun entry=>negb(nameStrEq(fst entry)(nameStrWords key)))
  (mapEntries(handle NameKind*list nat)(word*list nat)(handle NameKind)nameStrWords xs).
Proof. apply map_entries_filter;exact encoded_name_string_equality. Qed.

Theorem string_entries_put_projection key h xs :
 mapEntries(handle NameKind*list nat)(word*list nat)(handle NameKind)nameStrWords
  (putEntry nStringKeyEq key h xs)=
 putEntry nameStrEq(nameStrWords key)h
  (mapEntries(handle NameKind*list nat)(word*list nat)(handle NameKind)nameStrWords xs).
Proof. apply map_entries_put;exact encoded_name_string_equality. Qed.

Theorem string_table_find_projection tb parent payload :
 find nameStrEq(strRows(nTablesWords tb))(encode parent,payload)=
 nTableFind tb(NString parent payload).
Proof.
 change(find nameStrEq
  (tableMap(handle NameKind*list nat)(word*list nat)(handle NameKind)word word
   nameStrWords(fun d=>d)(nStrs tb))(nameStrWords(parent,payload))=
  find nStringKeyEq(nStrs tb)(parent,payload)).
 apply table_map_find;exact encoded_name_string_equality.
Qed.

Theorem string_table_push_projection tb parent payload d h :
 nameTableWords(handle NameKind*list nat)(word*list nat)nameStrWords
  (push nStringKeyEq tb(parent,payload)d h)=
 push nameStrEq(nameTableWords(handle NameKind*list nat)(word*list nat)nameStrWords tb)
  (encode parent,payload)d h.
Proof. unfold nameTableWords;apply table_map_push;exact encoded_name_string_equality. Qed.

Theorem string_rows_push_projection tb parent payload d h :
 nTablesWords(nTablePush tb(NString parent payload)d h)=
 pushNameRows(nTablesWords tb)(NodeStr(encode parent)payload)d h.
Proof.
 unfold nTablePush,nTablesWords,pushNameRows;
 cbn[nAnons nStrs nNums anonRows strRows numRows].
 rewrite string_table_push_projection;reflexivity.
Qed.

Theorem string_append_projection hashes st parent payload :
 nStoreGraph(nStoreAppend hashes st(NString parent payload))=
 appendNameGraph(nStoreGraph st)(nScratchOn st)(NodeStr(encode parent)payload)
  (nStoreDerOfView hashes st(NString parent payload))(nStoreFresh st(NString parent payload)).
Proof.
 unfold nStoreGraph,nStoreAppend,appendNameGraph;
 cbn[nPers nScr nScratchOn persistentNames scratchNames nameScratchOpen].
 destruct(nScratchOn st);rewrite string_rows_push_projection;reflexivity.
Qed.

Theorem string_rows_size_projection tb parent payload :
 List.length(nodes(strRows(nTablesWords tb)))=nTableSizeOf tb(NString parent payload).
Proof.
 change(List.length(nodes(nameTableWords(handle NameKind*list nat)(word*list nat)
  nameStrWords(nStrs tb)))=List.length(nodes(nStrs tb))).
 apply table_map_nodes_length.
Qed.

Theorem string_rows_node_projection tb i :
 nth_error(nodes(strRows(nTablesWords tb)))i=
 option_map nameStrWords(nth_error(nodes(nStrs tb))i).
Proof. apply table_map_node. Qed.

Theorem string_rows_derived_projection tb :
 derived(strRows(nTablesWords tb))=derived(nStrs tb).
Proof.
 change(map(fun d:word=>d)(derived(nStrs tb))=derived(nStrs tb));apply map_id.
Qed.

Theorem string_fresh_projection tb parent payload tr : 0<=HU tr<2 ->
 Z.of_nat(nTableSizeOf tb(NString parent payload))<nameIndexCap ->
 decode(makeHandle(constructorSchema CStr)(W(HU tr))
  (W(Z.of_nat(nTableSizeOf tb(NString parent payload)))))=
 nFreshHandle tb(NString parent payload)tr.
Proof.
 intros Tier Cap.
 change(decode(narrowWord(W 1)(W(HU tr))
  (W(Z.of_nat(nTableSizeOf tb(NString parent payload)))))=
  nFreshHandle tb(NString parent payload)tr).
 assert(Count:0<=Z.of_nat(nTableSizeOf tb(NString parent payload))<67108864)
  by(unfold nameIndexCap in Cap;pose proof(Nat2Z.is_nonneg(nTableSizeOf tb(NString parent payload)));lia).
 assert(TW:U(W(HU tr))=HU tr)by(rewrite U_W;apply Z.mod_small;unfold wordModulus;lia).
 assert(IW:U(W(Z.of_nat(nTableSizeOf tb(NString parent payload))))=
  Z.of_nat(nTableSizeOf tb(NString parent payload)))
  by(rewrite U_W;apply Z.mod_small;unfold wordModulus;lia).
 rewrite decode_narrow_word by(rewrite ?TW,?IW;try reflexivity;lia).
 rewrite TW,IW;reflexivity.
Qed.

Theorem string_fresh_word tb parent payload tr : 0<=HU tr<2 ->
 Z.of_nat(nTableSizeOf tb(NString parent payload))<nameIndexCap ->
 makeHandle(constructorSchema CStr)(W(HU tr))
  (W(Z.of_nat(nTableSizeOf tb(NString parent payload))))=
 encode(nFreshHandle tb(NString parent payload)tr).
Proof.
 intros Tier Cap;rewrite <-(string_fresh_projection tb parent payload tr Tier Cap).
 symmetry;apply encode_decode;apply schema_handle_fit;[apply constructor_schema_wf| |].
 - rewrite U_W,Z.mod_small;unfold wordModulus in *;lia.
 - change(U(W(Z.of_nat(nTableSizeOf tb(NString parent payload))))<67108864).
   rewrite U_W,Z.mod_small;unfold nameIndexCap,wordModulus in *;
    pose proof(Nat2Z.is_nonneg(nTableSizeOf tb(NString parent payload)));lia.
Qed.

Definition stringTypedTier (st:NStore) (scratch:bool) := if scratch then nScr st else nPers st.
Definition stringPhysicalTier (scratch:bool) := if scratch then W 1 else W 0.
Definition stringProjectedRows (st:NStore) (scratch:bool) := strRows(nTablesWords(stringTypedTier st scratch)).

Theorem string_selected_find st scratch parent payload :
 find nameStrEq(stringProjectedRows st scratch)(encode parent,payload)=
 nTableFind(stringTypedTier st scratch)(NString parent payload).
Proof. apply string_table_find_projection. Qed.

End AguaLTypedNameStringProjection.
Print Assumptions AguaLTypedNameStringProjection.string_entries_put_projection.
Print Assumptions AguaLTypedNameStringProjection.string_table_find_projection.
Print Assumptions AguaLTypedNameStringProjection.string_append_projection.
Print Assumptions AguaLTypedNameStringProjection.string_rows_derived_projection.
Print Assumptions AguaLTypedNameStringProjection.string_fresh_word.
