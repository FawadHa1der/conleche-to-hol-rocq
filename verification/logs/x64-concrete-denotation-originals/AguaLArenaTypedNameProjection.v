(** Concrete NStore projection to the physical name graph. All three node
    arrays, all derived hashes, and all cons-map entries are retained. Typed
    parent handles become their canonical words; natural-number payloads
    become words only in this physical projection, never in the typed store.

    String components follow Syntax.Name's UTF-8 BYTE-list convention. This
    map preserves those lists literally; it neither asserts that arbitrary
    lists are valid UTF-8 nor identifies an abstract hash with physical FNV.

    Numeric readback requires the explicit < 2^64 node constraint below,
    corresponding to NnRecRel's physicalNumber.toNat = abstractNumber.
    It is not a global injectivity claim for Nat-to-word map keys: faithful
    cons-map lookup additionally needs appropriate bounded-entry/query
    invariants. None are silently inferred from the node constraint. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaLArenaHandle AguaLArenaTable
 AguaLArenaTableMap AguaLArenaTypedNameLevelStore AguaLArenaNameGraph.
Import ListNotations X64Words AguaLArenaHandle AguaLArenaTable
 AguaLArenaTableMap AguaLArenaTypedNameLevelStore AguaLArenaNameGraph.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaTypedNameProjection.

Definition nameTableWords (A B:Type) (keyMap:A->B)
 (tb:table A (handle NameKind) word) : table B (handle NameKind) word :=
 tableMap A B (handle NameKind) word word keyMap (fun d=>d) tb.

Definition nameStrWords (p:handle NameKind * list nat) : word * list nat :=
 (encode(fst p),snd p).
Definition nameNumWords (p:handle NameKind * nat) : word * word :=
 (encode(fst p),W(Z.of_nat(snd p))).

Definition nTablesWords (tb:NTables) : nameTables := NameTables
 (nameTableWords unit unit (fun x=>x)(nAnons tb))
 (nameTableWords (handle NameKind * list nat) (word * list nat) nameStrWords(nStrs tb))
 (nameTableWords (handle NameKind * nat) (word * word) nameNumWords(nNums tb)).
Definition nStoreGraph (st:NStore) : nameGraph :=
 NameGraph(nTablesWords(nPers st))(nTablesWords(nScr st))(nScratchOn st).
Definition nNodeWords (v:NNodeView) : nameNode := match v with
 | NAnonymous=>NodeAnon
 | NString p s=>NodeStr(encode p)s
 | NNumber p n=>NodeNum(encode p)(W(Z.of_nat n))
 end.

(** Store.lean's counts include both tiers even when scratch is closed. *)
Definition nTableCount (tb:NTables) : nat :=
 (List.length(nodes(nAnons tb))+List.length(nodes(nStrs tb))+
  List.length(nodes(nNums tb)))%nat.
Definition nNodeCount (st:NStore) : nat :=
 (nTableCount(nPers st)+nTableCount(nScr st))%nat.
Definition nameTableNodeCount (rows:nameTables) : nat :=
 (List.length(nodes(anonRows rows))+List.length(nodes(strRows rows))+
  List.length(nodes(numRows rows)))%nat.
Definition nameGraphNodeCount (graph:nameGraph) : nat :=
 (nameTableNodeCount(persistentNames graph)+nameTableNodeCount(scratchNames graph))%nat.

Definition NameNumberFits (n:nat) : Prop := Z.of_nat n<wordModulus.
Definition NTableNumbersFit (tb:NTables) : Prop :=
 forall i p n,nth_error(nodes(nNums tb))i=Some(p,n)->NameNumberFits n.
Definition NStoreNumbersFit (st:NStore) : Prop :=
 NTableNumbersFit(nPers st) /\ NTableNumbersFit(nScr st).

Theorem name_table_words_fields A B keyMap tb :
 nodes(nameTableWords A B keyMap tb)=map keyMap(nodes tb) /\
 derived(nameTableWords A B keyMap tb)=derived tb /\
 entries(nameTableWords A B keyMap tb)=
  map(fun entry=>(keyMap(fst entry),snd entry))(entries tb).
Proof.
 unfold nameTableWords,tableMap,mapEntries;cbn[nodes derived entries].
 rewrite map_id;repeat split;reflexivity.
Qed.

Theorem name_table_words_node A B keyMap tb i :
 nth_error(nodes(nameTableWords A B keyMap tb))i=
 option_map keyMap(nth_error(nodes tb)i).
Proof. unfold nameTableWords;apply table_map_node. Qed.

Theorem n_tables_words_count tb : nameTableNodeCount(nTablesWords tb)=nTableCount tb.
Proof.
 unfold nameTableNodeCount,nTableCount,nTablesWords,nameTableWords.
 cbn[anonRows strRows numRows];rewrite !table_map_nodes_length;reflexivity.
Qed.

Theorem n_store_graph_count st : nameGraphNodeCount(nStoreGraph st)=nNodeCount st.
Proof.
 unfold nameGraphNodeCount,nNodeCount,nStoreGraph;cbn[persistentNames scratchNames].
 rewrite !n_tables_words_count;reflexivity.
Qed.

Theorem n_tables_words_empty : nTablesWords nTablesEmpty=emptyNameTables.
Proof. reflexivity. Qed.
Theorem n_store_graph_empty : nStoreGraph nStoreEmpty=emptyNameGraph.
Proof. reflexivity. Qed.
Theorem n_store_graph_enable st : nStoreGraph(nEnableScratch st)=
 NameGraph(nTablesWords(nPers st))emptyNameTables true.
Proof. reflexivity. Qed.
Theorem n_store_graph_drop st : nStoreGraph(nDropScratch st)=
 NameGraph(nTablesWords(nPers st))emptyNameTables false.
Proof. reflexivity. Qed.

Theorem n_table_numbers_fit_empty : NTableNumbersFit nTablesEmpty.
Proof.
 intros i p n Row;change(nth_error [] i=Some(p,n))in Row.
 rewrite nth_error_nil in Row;discriminate.
Qed.
Theorem n_store_numbers_fit_empty : NStoreNumbersFit nStoreEmpty.
Proof. split;apply n_table_numbers_fit_empty. Qed.
Theorem n_store_numbers_fit_enable st : NStoreNumbersFit st -> NStoreNumbersFit(nEnableScratch st).
Proof. intros[P S];split;[exact P|apply n_table_numbers_fit_empty]. Qed.
Theorem n_store_numbers_fit_drop st : NStoreNumbersFit st -> NStoreNumbersFit(nDropScratch st).
Proof. intros[P S];split;[exact P|apply n_table_numbers_fit_empty]. Qed.

Theorem name_number_word_roundtrip n : NameNumberFits n ->
 Z.to_nat(U(W(Z.of_nat n)))=n.
Proof.
 intro Fit;rewrite U_W,Z.mod_small;[apply Nat2Z.id|].
 split;[apply Nat2Z.is_nonneg|exact Fit].
Qed.

Theorem encoded_handle_fit k (h:handle k) : U(encode h)<hmodulus.
Proof.
 unfold encode;rewrite U_W,Z.mod_small.
 - exact(proj2(value_range k h)).
 - pose proof(value_range k h);unfold hmodulus,wordModulus in *;lia.
Qed.

Theorem n_table_view_projection tb h :
 nameNodeAt(nTablesWords tb)(tag h)(Z.to_nat(index h))=
 option_map nNodeWords(nTableGet tb h).
Proof.
 unfold nameNodeAt,nTableGet;cbn[nTablesWords anonRows strRows numRows].
 rewrite !name_table_words_node.
 destruct(tag h=?0).
 - destruct(nth_error(nodes(nAnons tb))(Z.to_nat(index h)));reflexivity.
 - destruct(tag h=?1).
   + destruct(nth_error(nodes(nStrs tb))(Z.to_nat(index h)))as[[p s]|];reflexivity.
   + destruct(tag h=?2);[|reflexivity].
     destruct(nth_error(nodes(nNums tb))(Z.to_nat(index h)))as[[p n]|];reflexivity.
Qed.

Lemma n_table_wide_absent tb h : isWide h=true -> nTableGet tb h=None.
Proof.
 intro Wide;assert(Tag:tag h=4)by(unfold tag;rewrite Wide;reflexivity).
 unfold nTableGet;rewrite Tag;reflexivity.
Qed.

Theorem n_store_view_projection st w : U w<hmodulus ->
 nameView(nStoreGraph st)w=option_map nNodeWords(nStoreView st(@decode NameKind w)).
Proof.
 intro Fit;unfold nameView;rewrite(proj2(Z.ltb_lt _ _)Fit).
 unfold nameRowsAt,nStoreGraph,nStoreView,persistent.
 cbn[persistentNames scratchNames nameScratchOpen].
 destruct(isWide(@decode NameKind w))eqn:Wide;cbn[negb andb].
 - rewrite(n_table_wide_absent(nPers st)(@decode NameKind w)Wide),
     (n_table_wide_absent(nScr st)(@decode NameKind w)Wide).
   destruct(tier(@decode NameKind w)=?0);[reflexivity|destruct(nScratchOn st);reflexivity].
 - destruct(tier(@decode NameKind w)=?0);cbn[orb].
   + apply n_table_view_projection.
   + destruct(nScratchOn st);[apply n_table_view_projection|reflexivity].
Qed.

Theorem n_store_encoded_view st h :
 nameView(nStoreGraph st)(encode h)=option_map nNodeWords(nStoreView st h).
Proof.
 rewrite(n_store_view_projection st(encode h)(encoded_handle_fit NameKind h)),decode_encode.
 reflexivity.
Qed.

Lemma n_table_number_fits tb h p n : NTableNumbersFit tb ->
 nTableGet tb h=Some(NNumber p n)->NameNumberFits n.
Proof.
 intros Fits;unfold nTableGet.
 destruct(tag h=?0).
 - destruct(nth_error(nodes(nAnons tb))(Z.to_nat(index h)));discriminate.
 - destruct(tag h=?1).
   + destruct(nth_error(nodes(nStrs tb))(Z.to_nat(index h)))as[[q s]|];discriminate.
   + destruct(tag h=?2);[|discriminate].
     destruct(nth_error(nodes(nNums tb))(Z.to_nat(index h)))as[[q k]|]eqn:Row;[|discriminate].
     cbn[option_map fst snd];intro View;inversion View;subst.
     eapply Fits;exact Row.
Qed.

Theorem n_store_number_fits st h p n : NStoreNumbersFit st ->
 nStoreView st h=Some(NNumber p n)->NameNumberFits n.
Proof.
 intros[P S];unfold nStoreView;destruct(persistent h).
 - apply n_table_number_fits;exact P.
 - destruct(nScratchOn st);[apply n_table_number_fits;exact S|discriminate].
Qed.

End AguaLArenaTypedNameProjection.
Print Assumptions AguaLArenaTypedNameProjection.n_store_encoded_view.
Print Assumptions AguaLArenaTypedNameProjection.n_store_number_fits.
Print Assumptions AguaLArenaTypedNameProjection.n_store_graph_count.
