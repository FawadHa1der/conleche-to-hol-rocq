(** Exact finite-fuel LStore readback from pinned ConRon/Arena/Denote.lean:
    level recursion consumes the supplied level fuel, while EVERY parameter
    leaf calls denoteN on the actual nested NStore at that store's own
    nodeCount+1. The nested name store and its independent scratch flag are
    not replaced by an unrelated name decoder.

    The node projection below deliberately concerns node arrays only. It is
    implied by the full five-table projection, but has no dependence on the
    leaf metadata proofs: denotation does not inspect derived hashes/flags.
    No stored-column correctness, live-handle totality, rank invariant,
    canonical-fuel sufficiency, or full NStoreWF/LStoreWF is assumed or
    established here. Source String validity remains the explicit encoding
    boundary documented in TypedNameDenotation. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith.
From ConLeche Require Import Syntax X64Words AguaLArenaHandle AguaLArenaTable
 AguaLArenaTypedNameLevelStore AguaLArenaTypedNameProjection
 AguaLArenaTypedNameDenotation AguaLArenaNameSyntax AguaLArenaNameStores
 AguaLArenaNameMemorySyntax AguaLArenaLevelGraph AguaLArenaLevelDenotation
 AguaLArenaLevelSyntax AguaLArenaLevelNames.
Import X64Words AguaLArenaHandle AguaLArenaTable AguaLArenaTypedNameLevelStore
 AguaLArenaTypedNameProjection AguaLArenaTypedNameDenotation AguaLArenaNameSyntax
 AguaLArenaNameStores AguaLArenaNameMemorySyntax AguaLArenaLevelGraph
 AguaLArenaLevelDenotation AguaLArenaLevelSyntax AguaLArenaLevelNames.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaTypedLevelDenotation.

Definition levelPairNodeWords (p:handle LevelKind * handle LevelKind) : word * word :=
 (encode(fst p),encode(snd p)).
Definition levelNodeWords (v:LNodeView) : levelNode := match v with
 | LZeroView=>NodeZero
 | LSuccView u=>NodeSucc(encode u)
 | LMaxView u v=>NodeMax(encode u)(encode v)
 | LIMaxView u v=>NodeIMax(encode u)(encode v)
 | LParamView n=>NodeParam(encode n)
 end.

Definition LevelTableNodesProjection (tb:LTables) (rows:levelTables) : Prop :=
 nodes(zeroRows rows)=nodes(lZeros tb) /\
 nodes(succRows rows)=map(@encode LevelKind)(nodes(lSuccs tb)) /\
 nodes(maxRows rows)=map levelPairNodeWords(nodes(lMaxs tb)) /\
 nodes(imaxRows rows)=map levelPairNodeWords(nodes(lIMaxs tb)) /\
 nodes(paramRows rows)=map(@encode NameKind)(nodes(lParams tb)).
Definition LevelNodesProjection (st:LStore) (graph:levelGraph) : Prop :=
 levelScratchOpen graph=lScratchOn st /\
 LevelTableNodesProjection(lPers st)(persistentLevels graph) /\
 LevelTableNodesProjection(lScr st)(scratchLevels graph).

Definition lTableCount (tb:LTables) : nat :=
 (List.length(nodes(lZeros tb))+List.length(nodes(lSuccs tb))+
  List.length(nodes(lMaxs tb))+List.length(nodes(lIMaxs tb))+
  List.length(nodes(lParams tb)))%nat.
Definition lNodeCount (st:LStore) : nat :=
 (lTableCount(lPers st)+lTableCount(lScr st))%nat.
Definition levelTableNodeCount (rows:levelTables) : nat :=
 (List.length(nodes(zeroRows rows))+List.length(nodes(succRows rows))+
  List.length(nodes(maxRows rows))+List.length(nodes(imaxRows rows))+
  List.length(nodes(paramRows rows)))%nat.
Definition levelGraphNodeCount (graph:levelGraph) : nat :=
 (levelTableNodeCount(persistentLevels graph)+levelTableNodeCount(scratchLevels graph))%nat.

Theorem level_table_nodes_count tb rows : LevelTableNodesProjection tb rows ->
 levelTableNodeCount rows=lTableCount tb.
Proof.
 intros[Zero[Succ[Max[IMax Param]]]];unfold levelTableNodeCount,lTableCount.
 rewrite Zero,Succ,Max,IMax,Param,!map_length;reflexivity.
Qed.

Theorem level_nodes_count st graph : LevelNodesProjection st graph ->
 levelGraphNodeCount graph=lNodeCount st.
Proof.
 intros[Open[P S]];unfold levelGraphNodeCount,lNodeCount.
 rewrite(level_table_nodes_count(lPers st)(persistentLevels graph)P),
  (level_table_nodes_count(lScr st)(scratchLevels graph)S);reflexivity.
Qed.

Theorem level_nodes_empty : LevelNodesProjection lStoreEmpty emptyLevelGraph.
Proof. repeat split;reflexivity. Qed.

Lemma l_table_nodes_view_projection tb rows h :
 LevelTableNodesProjection tb rows -> isWide h=false ->
 option_map fst(levelNodeAt rows(tag h)(Z.to_nat(index h)))=
 option_map levelNodeWords(lTableGet tb h).
Proof.
 intros[Zero[Succ[Max[IMax Param]]]]Narrow.
 unfold levelNodeAt,lTableGet.
 rewrite Zero,Succ,Max,IMax,Param,!nth_error_map.
 destruct(tag h=?0).
 - destruct(nth_error(nodes(lZeros tb))(Z.to_nat(index h)));reflexivity.
 - destruct(tag h=?1).
   + destruct(nth_error(nodes(lSuccs tb))(Z.to_nat(index h)));reflexivity.
   + destruct(tag h=?2).
     * destruct(nth_error(nodes(lMaxs tb))(Z.to_nat(index h)))as[[u v]|];reflexivity.
     * destruct(tag h=?3).
       -- destruct(nth_error(nodes(lIMaxs tb))(Z.to_nat(index h)))as[[u v]|];reflexivity.
       -- destruct(tag h=?4);[|reflexivity].
          rewrite Narrow;destruct(nth_error(nodes(lParams tb))(Z.to_nat(index h)));reflexivity.
Qed.

Theorem l_store_nodes_view_projection st graph w :
 LevelNodesProjection st graph -> U w<hmodulus ->
 option_map fst(levelView graph w)=
 option_map levelNodeWords(lStoreView st(@decode LevelKind w)).
Proof.
 intros[Open[P S]]Fit;unfold levelView;rewrite(proj2(Z.ltb_lt _ _)Fit),Open.
 unfold levelRowsAt,lStoreView,persistent.
 destruct(isWide(@decode LevelKind w))eqn:Wide;cbn[negb andb].
 - rewrite(proj1(l_table_wide_parameter_asymmetry(lPers st)(@decode LevelKind w)Wide)),
     (proj1(l_table_wide_parameter_asymmetry(lScr st)(@decode LevelKind w)Wide)).
   destruct(tier(@decode LevelKind w)=?0);[reflexivity|destruct(lScratchOn st);reflexivity].
 - destruct(tier(@decode LevelKind w)=?0);cbn[orb].
   + exact(l_table_nodes_view_projection(lPers st)(persistentLevels graph)(@decode LevelKind w)P Wide).
   + destruct(lScratchOn st);
       [exact(l_table_nodes_view_projection(lScr st)(scratchLevels graph)(@decode LevelKind w)S Wide)|reflexivity].
Qed.

Theorem l_store_encoded_nodes st graph h : LevelNodesProjection st graph ->
 option_map fst(levelView graph(encode h))=option_map levelNodeWords(lStoreView st h).
Proof.
 intro Projection.
 rewrite(l_store_nodes_view_projection st graph(encode h)Projection(encoded_handle_fit LevelKind h)),
  decode_encode;reflexivity.
Qed.

Fixpoint lDenoteAux (st:LStore) (fuel:nat) (h:handle LevelKind) : option Syntax.Level :=
 match fuel with
 | O=>None
 | Datatypes.S rest=>match lStoreView st h with
   | None=>None
   | Some LZeroView=>Some Syntax.LZero
   | Some(LSuccView u)=>option_map Syntax.LSucc(lDenoteAux st rest u)
   | Some(LMaxView u v)=>match lDenoteAux st rest u,lDenoteAux st rest v with
     | Some a,Some b=>Some(Syntax.LMax a b) | _,_=>None end
   | Some(LIMaxView u v)=>match lDenoteAux st rest u,lDenoteAux st rest v with
     | Some a,Some b=>Some(Syntax.LIMax a b) | _,_=>None end
   | Some(LParamView n)=>option_map Syntax.LParam(nDenote(lNames st)n)
   end
 end.
Definition lDenote (st:LStore) (h:handle LevelKind) : option Syntax.Level :=
 lDenoteAux st(Datatypes.S(lNodeCount st))h.

(** The name fuel does not depend on the remaining level fuel, on which
    level tier was selected, or on any unrelated name graph's size. *)
Theorem l_denote_aux_parameter st fuel h name :
 lStoreView st h=Some(LParamView name)->
 lDenoteAux st(Datatypes.S fuel)h=
 option_map Syntax.LParam(nDenoteAux(lNames st)(Datatypes.S(nNodeCount(lNames st)))name).
Proof. intro View;cbn[lDenoteAux];rewrite View;reflexivity. Qed.

Lemma syntax_level_step names graph fuel w :
 denoteSyntaxLevel names graph(Datatypes.S fuel)w=
 match option_map fst(levelView graph w) with
 | None=>None
 | Some NodeZero=>Some Syntax.LZero
 | Some(NodeSucc u)=>option_map Syntax.LSucc(denoteSyntaxLevel names graph fuel u)
 | Some(NodeMax u v)=>match denoteSyntaxLevel names graph fuel u,denoteSyntaxLevel names graph fuel v with
   | Some a,Some b=>Some(Syntax.LMax a b) | _,_=>None end
 | Some(NodeIMax u v)=>match denoteSyntaxLevel names graph fuel u,denoteSyntaxLevel names graph fuel v with
   | Some a,Some b=>Some(Syntax.LIMax a b) | _,_=>None end
 | Some(NodeParam n)=>option_map Syntax.LParam(names n)
 end.
Proof.
 unfold denoteSyntaxLevel;cbn[denoteLevel].
 destruct(levelView graph w)as[[v d]|];[destruct v as[|u|u v|u v|n]|];
  cbn[option_map fst];try reflexivity.
 - destruct(denoteLevel Syntax.Name names graph fuel u);reflexivity.
 - destruct(denoteLevel Syntax.Name names graph fuel u),
     (denoteLevel Syntax.Name names graph fuel v);reflexivity.
 - destruct(denoteLevel Syntax.Name names graph fuel u),
     (denoteLevel Syntax.Name names graph fuel v);reflexivity.
 - destruct(names n);reflexivity.
Qed.

Theorem l_denote_aux_projection st graph fuel h :
 LevelNodesProjection st graph -> NStoreNumbersFit(lNames st) ->
 denoteSyntaxLevel
  (denoteSyntaxName(nStoreGraph(lNames st))(Datatypes.S(nNodeCount(lNames st))))
  graph fuel(encode h)=lDenoteAux st fuel h.
Proof.
 intros Projection Fits;revert h;induction fuel as[|fuel IH];intro h;[reflexivity|].
 rewrite syntax_level_step;cbn[lDenoteAux].
 rewrite(l_store_encoded_nodes st graph h Projection).
 destruct(lStoreView st h)as[v|];[destruct v as[|u|u v|u v|n]|];
   cbn[option_map levelNodeWords];try reflexivity.
 - rewrite IH;reflexivity.
 - rewrite !IH;reflexivity.
 - rewrite !IH;reflexivity.
 - rewrite(n_denote_projection(lNames st)n Fits);reflexivity.
Qed.

Theorem l_denote_projection st graph h :
 LevelNodesProjection st graph -> NStoreNumbersFit(lNames st) ->
 denoteSyntaxLevel
  (denoteSyntaxName(nStoreGraph(lNames st))(Datatypes.S(nNodeCount(lNames st))))
  graph(Datatypes.S(lNodeCount st))(encode h)=lDenote st h.
Proof. unfold lDenote;apply l_denote_aux_projection. Qed.

Theorem l_denote_aux_projection_word st graph fuel w :
 LevelNodesProjection st graph -> NStoreNumbersFit(lNames st) -> U w<hmodulus ->
 denoteSyntaxLevel
  (denoteSyntaxName(nStoreGraph(lNames st))(Datatypes.S(nNodeCount(lNames st))))
  graph fuel w=lDenoteAux st fuel(@decode LevelKind w).
Proof.
 intros Projection Fits Fit;rewrite <- (encode_decode LevelKind w Fit) at 1.
 apply l_denote_aux_projection;assumption.
Qed.

Theorem l_denote_projection_graph_count st graph h :
 LevelNodesProjection st graph -> NStoreNumbersFit(lNames st) ->
 denoteSyntaxLevel
  (denoteSyntaxName(nStoreGraph(lNames st))(Datatypes.S(nNodeCount(lNames st))))
  graph(Datatypes.S(levelGraphNodeCount graph))(encode h)=lDenote st h.
Proof.
 intros Projection Fits;rewrite(level_nodes_count st graph Projection).
 apply l_denote_projection;assumption.
Qed.

(** This memory specialization replaces parameter-name reads by their real
    physical record/pool reads using NameStores. Level-node recursion still
    uses the explicitly related graph; this is not a claim about a complete
    physical level decoder or an x64 execution. *)
Theorem l_denote_aux_memory st graph m fuel h :
 LevelNodesProjection st graph -> NStoreNumbersFit(lNames st) ->
 NameStores(nStoreGraph(lNames st))m ->
 denoteSyntaxLevel(denoteMemorySyntaxName m(Datatypes.S(nNodeCount(lNames st))))
  graph fuel(encode h)=lDenoteAux st fuel h.
Proof.
 intros Projection Fits Stores.
 transitivity(denoteSyntaxLevel
  (denoteSyntaxName(nStoreGraph(lNames st))(Datatypes.S(nNodeCount(lNames st))))graph fuel(encode h)).
 - unfold denoteSyntaxLevel;f_equal;apply name_decoder_congruence.
   intro w;apply name_memory_syntax_readback;exact Stores.
 - apply l_denote_aux_projection;assumption.
Qed.

Theorem l_denote_memory st graph m h :
 LevelNodesProjection st graph -> NStoreNumbersFit(lNames st) ->
 NameStores(nStoreGraph(lNames st))m ->
 denoteSyntaxLevel(denoteMemorySyntaxName m(Datatypes.S(nNodeCount(lNames st))))
  graph(Datatypes.S(lNodeCount st))(encode h)=lDenote st h.
Proof. unfold lDenote;apply l_denote_aux_memory. Qed.

Theorem l_denote_aux_memory_word st graph m fuel w :
 LevelNodesProjection st graph -> NStoreNumbersFit(lNames st) ->
 NameStores(nStoreGraph(lNames st))m -> U w<hmodulus ->
 denoteSyntaxLevel(denoteMemorySyntaxName m(Datatypes.S(nNodeCount(lNames st))))
  graph fuel w=lDenoteAux st fuel(@decode LevelKind w).
Proof.
 intros Projection Fits Stores Fit;rewrite <- (encode_decode LevelKind w Fit) at 1.
 apply l_denote_aux_memory;assumption.
Qed.

End AguaLArenaTypedLevelDenotation.
Print Assumptions AguaLArenaTypedLevelDenotation.l_store_encoded_nodes.
Print Assumptions AguaLArenaTypedLevelDenotation.l_denote_aux_projection.
Print Assumptions AguaLArenaTypedLevelDenotation.l_denote_memory.
