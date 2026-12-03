(** Exact numeric-name table/find/push/fresh projection, with bounded
    cons support derived from full NWFAt rather than global Nat-to-word
    injectivity. The complete derived hash column is preserved literally;
    no equation identifies it with the physical slot FNV fingerprint.
    Numeric representability is established after the actual typed append
    and intern operations, including hit branches and both storage tiers. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaLArenaHandle AguaLArenaHandleWords
 AguaLArenaSchema AguaLArenaSchemas AguaLArenaTable AguaLArenaTableMap AguaLArenaPairFind
 AguaLArenaNameGraph AguaLArenaNameGraphAppend AguaLArenaTypedNameLevelStore
 AguaLArenaTypedNameOperations AguaLArenaTypedNameProjection AguaLArenaTypedNameWF
 AguaLArenaTypedNameInternTables AguaLArenaTypedNameInternAppend AguaLArenaTypedNameIntern
 AguaLArenaTypedNameNumberKeys.
Import ListNotations X64Words AguaLArenaHandle AguaLArenaHandleWords
 AguaLArenaSchema AguaLArenaSchemas AguaLArenaTable AguaLArenaTableMap AguaLArenaPairFind
 AguaLArenaNameGraph AguaLArenaNameGraphAppend AguaLArenaTypedNameLevelStore
 AguaLArenaTypedNameOperations AguaLArenaTypedNameProjection AguaLArenaTypedNameWF
 AguaLArenaTypedNameInternTables AguaLArenaTypedNameInternAppend AguaLArenaTypedNameIntern
 AguaLArenaTypedNameNumberKeys.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaTypedNameNumberProjection.

Theorem number_table_find_projection tb parent number :
 NumberEntriesFit(entries(nNums tb)) -> NameNumberFits number ->
 find pairEq(numRows(nTablesWords tb))(encode parent,W(Z.of_nat number))=
 nTableFind tb(NNumber parent number).
Proof.
 intros Entries Number;change(
 findEntry pairEq(nameNumWords(parent,number))
  (mapEntries(handle NameKind*nat)(word*word)(handle NameKind)nameNumWords(entries(nNums tb)))=
 findEntry nNumberKeyEq(parent,number)(entries(nNums tb))).
 apply number_entries_find_projection;assumption.
Qed.
Theorem number_find_persistent_projection hashes st rank parent number :
 NWFAt hashes st rank -> NStoreNumbersFit st -> NameNumberFits number ->
 find pairEq(numRows(persistentNames(nStoreGraph st)))(encode parent,W(Z.of_nat number))=
 nTableFind(nPers st)(NNumber parent number).
Proof.
 intros WF Fits Number;apply number_table_find_projection;[|exact Number].
 exact(number_entries_fit_persistent hashes st rank WF Fits).
Qed.
Theorem number_find_scratch_projection hashes st rank parent number :
 NWFAt hashes st rank -> NStoreNumbersFit st -> NameNumberFits number ->
 find pairEq(numRows(scratchNames(nStoreGraph st)))(encode parent,W(Z.of_nat number))=
 nTableFind(nScr st)(NNumber parent number).
Proof.
 intros WF Fits Number;apply number_table_find_projection;[|exact Number].
 exact(number_entries_fit_scratch hashes st rank WF Fits).
Qed.
Theorem number_find_persistent_word hashes st rank parent num :
 NWFAt hashes st rank -> NStoreNumbersFit st ->
 find pairEq(numRows(persistentNames(nStoreGraph st)))(encode parent,num)=
 nTableFind(nPers st)(NNumber parent(Z.to_nat(U num))).
Proof.
 intros WF Fits;rewrite <-(word_number_encode num)at 1.
 exact(number_find_persistent_projection hashes st rank parent(Z.to_nat(U num))
  WF Fits(word_number_fits num)).
Qed.
Theorem number_find_scratch_word hashes st rank parent num :
 NWFAt hashes st rank -> NStoreNumbersFit st ->
 find pairEq(numRows(scratchNames(nStoreGraph st)))(encode parent,num)=
 nTableFind(nScr st)(NNumber parent(Z.to_nat(U num))).
Proof.
 intros WF Fits;rewrite <-(word_number_encode num)at 1.
 exact(number_find_scratch_projection hashes st rank parent(Z.to_nat(U num))
  WF Fits(word_number_fits num)).
Qed.

Lemma number_table_push_projection tb parent number d h :
 NumberEntriesFit(entries tb) -> NameNumberFits number ->
 nameTableWords(handle NameKind*nat)(word*word)nameNumWords
  (push nNumberKeyEq tb(parent,number)d h)=
 push pairEq(nameTableWords(handle NameKind*nat)(word*word)nameNumWords tb)
  (encode parent,W(Z.of_nat number))d h.
Proof.
 intros Entries Number;unfold nameTableWords,tableMap;cbn[push nodes derived entries].
 rewrite !map_app;cbn[map];rewrite !map_id.
 rewrite(number_entries_put_projection(parent,number)h(entries tb)Number Entries);reflexivity.
Qed.
Theorem number_rows_push_projection tb parent number d h :
 NumberEntriesFit(entries(nNums tb)) -> NameNumberFits number ->
 nTablesWords(nTablePush tb(NNumber parent number)d h)=
 pushNameRows(nTablesWords tb)(NodeNum(encode parent)(W(Z.of_nat number)))d h.
Proof.
 intros Entries Number;unfold nTablePush,nTablesWords,pushNameRows;
 cbn[nAnons nStrs nNums anonRows strRows numRows].
 rewrite(number_table_push_projection(nNums tb)parent number d h Entries Number);reflexivity.
Qed.
Theorem number_append_projection hashes st rank parent number :
 NWFAt hashes st rank -> NStoreNumbersFit st -> NameNumberFits number ->
 nStoreGraph(nStoreAppend hashes st(NNumber parent number))=
 appendNameGraph(nStoreGraph st)(nScratchOn st)
  (NodeNum(encode parent)(W(Z.of_nat number)))
  (nStoreDerOfView hashes st(NNumber parent number))(nStoreFresh st(NNumber parent number)).
Proof.
 intros WF Fits Number.
 pose proof(number_entries_fit_persistent hashes st rank WF Fits)as P.
 pose proof(number_entries_fit_scratch hashes st rank WF Fits)as S.
 unfold nStoreGraph,nStoreAppend,appendNameGraph;
 cbn[nPers nScr nScratchOn persistentNames scratchNames nameScratchOpen].
 destruct(nScratchOn st);
 rewrite number_rows_push_projection by assumption;reflexivity.
Qed.
Theorem number_rows_size_projection tb parent number :
 List.length(nodes(numRows(nTablesWords tb)))=nTableSizeOf tb(NNumber parent number).
Proof.
 change(List.length(nodes(nameTableWords(handle NameKind*nat)(word*word)nameNumWords(nNums tb)))=
  List.length(nodes(nNums tb))).
 apply table_map_nodes_length.
Qed.

Theorem number_fresh_projection tb parent number tr : 0<=HU tr<2 ->
 Z.of_nat(nTableSizeOf tb(NNumber parent number))<nameIndexCap ->
 decode(makeHandle(constructorSchema CNum)(W(HU tr))
  (W(Z.of_nat(nTableSizeOf tb(NNumber parent number)))))=
 nFreshHandle tb(NNumber parent number)tr.
Proof.
 intros Tier Cap.
 change(decode(narrowWord(W 2)(W(HU tr))
  (W(Z.of_nat(nTableSizeOf tb(NNumber parent number)))))=
  nFreshHandle tb(NNumber parent number)tr).
 assert(Count:0<=Z.of_nat(nTableSizeOf tb(NNumber parent number))<67108864)
  by(unfold nameIndexCap in Cap;pose proof(Nat2Z.is_nonneg(nTableSizeOf tb(NNumber parent number)));lia).
 assert(TW:U(W(HU tr))=HU tr)by(rewrite U_W;apply Z.mod_small;unfold wordModulus;lia).
 assert(IW:U(W(Z.of_nat(nTableSizeOf tb(NNumber parent number))))=
  Z.of_nat(nTableSizeOf tb(NNumber parent number)))
  by(rewrite U_W;apply Z.mod_small;unfold wordModulus;lia).
 rewrite decode_narrow_word by(rewrite ?TW,?IW;try reflexivity;lia).
 rewrite TW,IW;reflexivity.
Qed.
Theorem number_fresh_word tb parent number tr : 0<=HU tr<2 ->
 Z.of_nat(nTableSizeOf tb(NNumber parent number))<nameIndexCap ->
 makeHandle(constructorSchema CNum)(W(HU tr))
  (W(Z.of_nat(nTableSizeOf tb(NNumber parent number))))=
 encode(nFreshHandle tb(NNumber parent number)tr).
Proof.
 intros Tier Cap;rewrite <-(number_fresh_projection tb parent number tr Tier Cap).
 symmetry;apply encode_decode;apply schema_handle_fit;[apply constructor_schema_wf| |].
 - rewrite U_W,Z.mod_small;unfold wordModulus in *;lia.
 - change(U(W(Z.of_nat(nTableSizeOf tb(NNumber parent number))))<67108864).
   rewrite U_W,Z.mod_small;unfold nameIndexCap,wordModulus in *;
    pose proof(Nat2Z.is_nonneg(nTableSizeOf tb(NNumber parent number)));lia.
Qed.

Theorem number_table_fit_push tb parent number d h :
 NTableNumbersFit tb -> NameNumberFits number ->
 NTableNumbersFit(nTablePush tb(NNumber parent number)d h).
Proof.
 intros Fits Number i p n Row.
 change(nth_error(nodes(nNums tb)++[(parent,number)])i=Some(p,n))in Row.
 rewrite n_nth_error_append_one in Row.
 destruct(Nat.eqb i(List.length(nodes(nNums tb)))).
 - injection Row as Parents Numbers;subst p n;exact Number.
 - exact(Fits i p n Row).
Qed.
Theorem number_append_fit hashes st parent number :
 NStoreNumbersFit st -> NameNumberFits number ->
 NStoreNumbersFit(nStoreAppend hashes st(NNumber parent number)).
Proof.
 intros[P S]Number;unfold NStoreNumbersFit,nStoreAppend;
 cbn[nPers nScr];destruct(nScratchOn st);split;
 try assumption;apply number_table_fit_push;assumption.
Qed.
Theorem number_intern_fit hashes st parent number :
 NStoreNumbersFit st -> NameNumberFits number ->
 NStoreNumbersFit(fst(nStoreIntern hashes st(NNumber parent number))).
Proof.
 intros Fits Number;rewrite n_intern_find_equation.
 destruct(nStoreFind st(NNumber parent number));cbn[fst];
 [exact Fits|apply number_append_fit;assumption].
Qed.
Theorem number_checked_fit hashes st parent number h st' :
 NStoreNumbersFit st -> NameNumberFits number ->
 nStoreInternChecked hashes st(NNumber parent number)=Some(h,st') -> NStoreNumbersFit st'.
Proof.
 intros Fits Number Checked.
 destruct(n_checked_result hashes st(NNumber parent number)h st' Checked)as[Intern Cap].
 pose proof(number_intern_fit hashes st parent number Fits Number)as After.
 rewrite Intern in After;exact After.
Qed.

End AguaLArenaTypedNameNumberProjection.
Print Assumptions AguaLArenaTypedNameNumberProjection.number_find_persistent_word.
Print Assumptions AguaLArenaTypedNameNumberProjection.number_find_scratch_word.
Print Assumptions AguaLArenaTypedNameNumberProjection.number_append_projection.
Print Assumptions AguaLArenaTypedNameNumberProjection.number_fresh_word.
Print Assumptions AguaLArenaTypedNameNumberProjection.number_checked_fit.
