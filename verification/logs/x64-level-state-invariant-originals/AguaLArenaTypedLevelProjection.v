(** Projection of the concrete typed level store onto the existing physical
    level graph. Every table's nodes, full derived column and cons entries
    participate in tableMap; only the hash component of each LDer is erased.

    The extra leaf constraints are precisely the level part of pinned
    ConAgua/Arena/ArenaRel.lean:311-312 (zeroHp and paramHp), using the
    ConstT/ConstT2 shape of LpColRel.lean:211-215. They include alignment and
    constrain the stored records; no semantic readback equation is assumed.
    Succ/max/imax flags are projected from their stored columns directly.

    This does not identify the nested NStore with the independent name graph,
    establish full LStoreWF, or realize the abstract hash primitive. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaLArenaHandle AguaLArenaTable
 AguaLArenaTableMap AguaLArenaColumns AguaLArenaAppendTable
 AguaLArenaUniverseListTables AguaLArenaTypedNameLevelStore
 AguaLArenaLevelGraph AguaLArenaLevelGraphView.
Import ListNotations X64Words AguaLArenaHandle AguaLArenaTable
 AguaLArenaTableMap AguaLArenaColumns AguaLArenaAppendTable
 AguaLArenaUniverseListTables AguaLArenaTypedNameLevelStore
 AguaLArenaLevelGraph AguaLArenaLevelGraphView.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaTypedLevelProjection.

Definition levelTableWords (A B:Type) (keyMap:A->B)
 (tb:table A (handle LevelKind) LDer) : table B (handle LevelKind) word :=
 tableMap A B (handle LevelKind) LDer word keyMap hpWord tb.

Definition levelPairWords (p:handle LevelKind * handle LevelKind) : word * word :=
 (encode(fst p),encode(snd p)).

Definition lTablesWords (tb:LTables) : levelTables := LevelTables
 (levelTableWords unit unit (fun x=>x)(lZeros tb))
 (levelTableWords (handle LevelKind) word (@encode LevelKind)(lSuccs tb))
 (levelTableWords (handle LevelKind * handle LevelKind) (word * word) levelPairWords(lMaxs tb))
 (levelTableWords (handle LevelKind * handle LevelKind) (word * word) levelPairWords(lIMaxs tb))
 (levelTableWords (handle NameKind) word (@encode NameKind)(lParams tb)).

Definition lStoreGraph (st:LStore) : levelGraph :=
 LevelGraph(lTablesWords(lPers st))(lTablesWords(lScr st))(lScratchOn st).

Definition lNodeWords (v:LNodeView) : levelNode := match v with
 | LZeroView=>NodeZero
 | LSuccView u=>NodeSucc(encode u)
 | LMaxView u v=>NodeMax(encode u)(encode v)
 | LIMaxView u v=>NodeIMax(encode u)(encode v)
 | LParamView n=>NodeParam(encode n)
 end.

(** Both clauses inspect actual stored LDer values and require one derived
    record per node. The hash component remains unconstrained. *)
Definition LTableLeafFlags (tb:LTables) : Prop :=
 ConstantColumn unit (handle LevelKind) LDer defaultLDer
  (fun d=>levelHasParameter d=false)(lZeros tb) /\
 ConstantColumn (handle NameKind) (handle LevelKind) LDer defaultLDer
  (fun d=>levelHasParameter d=true)(lParams tb).

Definition LevelLeafFlags (st:LStore) : Prop :=
 LTableLeafFlags(lPers st) /\ LTableLeafFlags(lScr st).

Theorem level_table_words_fields A B keyMap tb :
 nodes(levelTableWords A B keyMap tb)=map keyMap(nodes tb) /\
 derived(levelTableWords A B keyMap tb)=map hpWord(derived tb) /\
 entries(levelTableWords A B keyMap tb)=
  map(fun entry=>(keyMap(fst entry),snd entry))(entries tb).
Proof. repeat split;reflexivity. Qed.

Theorem level_table_words_node A B keyMap tb i :
 nth_error(nodes(levelTableWords A B keyMap tb))i=
 option_map keyMap(nth_error(nodes tb)i).
Proof. unfold levelTableWords;apply table_map_node. Qed.

Theorem level_table_words_derived_row A B keyMap tb i :
 nth_error(derived(levelTableWords A B keyMap tb))i=
 option_map hpWord(nth_error(derived tb)i).
Proof. unfold levelTableWords;apply table_map_derived_row. Qed.

Theorem level_table_words_derived_at A B keyMap tb i :
 derivedAt B (handle LevelKind) word (W 0)(levelTableWords A B keyMap tb)i=
 hpWord(derivedAt A (handle LevelKind) LDer defaultLDer tb i).
Proof.
 unfold derivedAt,levelTableWords.
 exact(table_map_derived_at A B (handle LevelKind) LDer word keyMap hpWord tb defaultLDer i).
Qed.

Theorem level_table_words_aligned A B keyMap tb :
 List.length(derived(levelTableWords A B keyMap tb))=
 List.length(nodes(levelTableWords A B keyMap tb)) <->
 List.length(derived tb)=List.length(nodes tb).
Proof.
 unfold levelTableWords;rewrite table_map_derived_length,table_map_nodes_length;reflexivity.
Qed.

Theorem l_tables_words_empty : lTablesWords lTablesEmpty=emptyLevelTables.
Proof. reflexivity. Qed.

Theorem l_store_graph_empty : lStoreGraph lStoreEmpty=emptyLevelGraph.
Proof. reflexivity. Qed.

Theorem l_table_leaf_flags_empty : LTableLeafFlags lTablesEmpty.
Proof. split;apply constant_empty. Qed.

Theorem level_leaf_flags_empty : LevelLeafFlags lStoreEmpty.
Proof. split;apply l_table_leaf_flags_empty. Qed.

(** Generic ConstT.push from LpColRel.lean:272ff. The premise constrains the
    newly stored record, rather than assuming the resulting store's flags. *)
Theorem constant_column_push (A I D:Type) (fallback:D) (P:D->Prop)
 (eq:A->A->bool) (tb:table A I D) (key:A) (d:D) (h:I) :
 ConstantColumn A I D fallback P tb -> P d ->
 ConstantColumn A I D fallback P(push eq tb key d h).
Proof.
 intros [Length Old] New;unfold ConstantColumn,DerivedRelation;split.
 - cbn[push nodes derived];rewrite !app_length,Length;reflexivity.
 - intros i x At;cbn[push nodes]in At.
   destruct(node_push_cases A(nodes tb)key i x At)as[[Inside Row]|[Last Same]].
   + unfold derivedAt;cbn[push derived];rewrite app_nth1 by lia;exact(Old i x Row).
   + subst i x;unfold derivedAt;cbn[push derived];rewrite app_nth2 by lia.
     rewrite Length,Nat.sub_diag;exact New.
Qed.

(** The two transparent field updates below only package leaf-table pushes;
    they do not claim to implement the complete LStore.intern operation. *)
Definition withLZeroTable (tb:LTables) (zeros:table unit (handle LevelKind) LDer) : LTables :=
 MakeLTables zeros(lSuccs tb)(lMaxs tb)(lIMaxs tb)(lParams tb).
Definition withLParamTable (tb:LTables) (params:table (handle NameKind) (handle LevelKind) LDer) : LTables :=
 MakeLTables(lZeros tb)(lSuccs tb)(lMaxs tb)(lIMaxs tb)params.

Theorem l_table_leaf_flags_push_zero tb eq d h :
 LTableLeafFlags tb -> levelHasParameter d=false ->
 LTableLeafFlags(withLZeroTable tb(push eq(lZeros tb)tt d h)).
Proof.
 intros [Zero Param] Bit;split.
 - apply constant_column_push;[exact Zero|exact Bit].
 - exact Param.
Qed.

Theorem l_table_leaf_flags_push_param tb eq name d h :
 LTableLeafFlags tb -> levelHasParameter d=true ->
 LTableLeafFlags(withLParamTable tb(push eq(lParams tb)name d h)).
Proof.
 intros [Zero Param] Bit;split.
 - exact Zero.
 - apply constant_column_push;[exact Param|exact Bit].
Qed.

(** Store.lean:637 and 645: the zero record is (1,false), and a
    parameter record's flag is true independently of its computed hash. *)
Theorem l_table_leaf_flags_push_zero_record tb eq h :
 LTableLeafFlags tb ->
 LTableLeafFlags(withLZeroTable tb(push eq(lZeros tb)tt(LevelDerived(W 1)false)h)).
Proof. intro Flags;apply l_table_leaf_flags_push_zero;[exact Flags|reflexivity]. Qed.

Theorem l_table_leaf_flags_push_param_record tb eq name hash h :
 LTableLeafFlags tb ->
 LTableLeafFlags(withLParamTable tb(push eq(lParams tb)name(LevelDerived hash true)h)).
Proof. intro Flags;apply l_table_leaf_flags_push_param;[exact Flags|reflexivity]. Qed.

Theorem level_leaf_flags_enable st : LevelLeafFlags st -> LevelLeafFlags(lEnableScratch st).
Proof. intros [P S];split;[exact P|apply l_table_leaf_flags_empty]. Qed.

Theorem level_leaf_flags_drop st : LevelLeafFlags st -> LevelLeafFlags(lDropScratch st).
Proof. intros [P S];split;[exact P|apply l_table_leaf_flags_empty]. Qed.

Theorem l_store_graph_enable st :
 lStoreGraph(lEnableScratch st)=LevelGraph(lTablesWords(lPers st))emptyLevelTables true.
Proof. reflexivity. Qed.

Theorem l_store_graph_drop st :
 lStoreGraph(lDropScratch st)=LevelGraph(lTablesWords(lPers st))emptyLevelTables false.
Proof. reflexivity. Qed.

(** The graph's zero/param constants agree with the stored columns only by
    the corresponding leaf clauses. Other arms use tableMap's derivedAt
    equation, including its exact default behavior. *)
Theorem l_table_view_projection tb h :
 LTableLeafFlags tb -> isWide h=false ->
 levelNodeAt(lTablesWords tb)(tag h)(Z.to_nat(index h))=
 option_map(fun v=>(lNodeWords v,hpWord(lTableDerAt tb h)))(lTableGet tb h).
Proof.
 intros [Zero Param] Narrow.
 unfold levelNodeAt,lTableGet,lTableDerAt.
 cbn[lTablesWords zeroRows succRows maxRows imaxRows paramRows].
 rewrite !level_table_words_node,!level_table_words_derived_at.
 destruct(tag h=?0)eqn:TagZero.
 - destruct(nth_error(nodes(lZeros tb))(Z.to_nat(index h)))as[x|]eqn:Row;
     cbn[option_map lNodeWords];[|reflexivity].
   unfold hpWord;rewrite(proj2 Zero _ _ Row);reflexivity.
 - destruct(tag h=?1)eqn:TagSucc.
   + destruct(nth_error(nodes(lSuccs tb))(Z.to_nat(index h)));reflexivity.
   + destruct(tag h=?2)eqn:TagMax.
     * destruct(nth_error(nodes(lMaxs tb))(Z.to_nat(index h)))as[[u v]|];reflexivity.
     * destruct(tag h=?3)eqn:TagIMax.
       -- destruct(nth_error(nodes(lIMaxs tb))(Z.to_nat(index h)))as[[u v]|];reflexivity.
       -- destruct(tag h=?4)eqn:TagParam;[|reflexivity].
          rewrite Narrow.
          destruct(nth_error(nodes(lParams tb))(Z.to_nat(index h)))as[n|]eqn:Row;
            cbn[option_map lNodeWords];[|reflexivity].
          unfold hpWord;rewrite(proj2 Param _ _ Row);reflexivity.
Qed.

(** This option-valued equation is valid even for fitting dangling or wide
    handles. An unconditional equality with graphHasParam would be false:
    a wide parameter handle has no view, but lTableDerAt still reads its
    parameter column, as the pinned source requires. *)
Theorem l_store_view_projection st w :
 LevelLeafFlags st -> U w<hmodulus ->
 levelView(lStoreGraph st)w=
 option_map(fun v=>(lNodeWords v,hpWord(lStoreDerived st(@decode LevelKind w))))
  (lStoreView st(@decode LevelKind w)).
Proof.
 intros [P S] Fit;unfold levelView.
 rewrite(proj2(Z.ltb_lt _ _)Fit).
 unfold levelRowsAt,lStoreGraph,lStoreView,lStoreDerived,persistent.
 cbn[persistentLevels scratchLevels levelScratchOpen].
 destruct(isWide(@decode LevelKind w))eqn:Wide;cbn[negb andb].
 - rewrite(proj1(l_table_wide_parameter_asymmetry(lPers st)(@decode LevelKind w)Wide)),
     (proj1(l_table_wide_parameter_asymmetry(lScr st)(@decode LevelKind w)Wide)).
   destruct(tier(@decode LevelKind w)=?0);[reflexivity|destruct(lScratchOn st);reflexivity].
 - destruct(tier(@decode LevelKind w)=?0);cbn[orb].
   + exact(l_table_view_projection(lPers st)(@decode LevelKind w)P Wide).
   + destruct(lScratchOn st);[exact(l_table_view_projection(lScr st)(@decode LevelKind w)S Wide)|reflexivity].
Qed.

Theorem l_store_successful_view st w node d :
 LevelLeafFlags st -> levelView(lStoreGraph st)w=Some(node,d) ->
 exists v,lStoreView st(@decode LevelKind w)=Some v /\
  node=lNodeWords v /\ d=hpWord(lStoreDerived st(@decode LevelKind w)).
Proof.
 intros Flags View.
 pose proof(level_view_fit(lStoreGraph st)w node d View)as Fit.
 rewrite(l_store_view_projection st w Flags Fit)in View.
 destruct(lStoreView st(@decode LevelKind w))as[v|]eqn:Read;[|discriminate].
 cbn[option_map]in View;inversion View;subst node d.
 exists v;repeat split;reflexivity.
Qed.

Theorem l_store_view_metadata st w node d :
 LevelLeafFlags st -> levelView(lStoreGraph st)w=Some(node,d) ->
 d=hpWord(lStoreDerived st(@decode LevelKind w)).
Proof.
 intros Flags View;destruct(l_store_successful_view st w node d Flags View)as[v[Read[Node Data]]].
 exact Data.
Qed.

End AguaLArenaTypedLevelProjection.
Print Assumptions AguaLArenaTypedLevelProjection.constant_column_push.
Print Assumptions AguaLArenaTypedLevelProjection.l_table_leaf_flags_push_zero.
Print Assumptions AguaLArenaTypedLevelProjection.l_table_leaf_flags_push_param.
Print Assumptions AguaLArenaTypedLevelProjection.l_store_view_projection.
Print Assumptions AguaLArenaTypedLevelProjection.l_store_view_metadata.
