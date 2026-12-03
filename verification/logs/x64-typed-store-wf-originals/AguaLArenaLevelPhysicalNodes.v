(** Physical level-node decoding from the actual five record tables.
    Unlike a supplied graph reader, this decoder reads constructor counts,
    actual word/packed record fields, and the physical scratch-open flag.
    Observation clauses are obtained from the existing complete LevelStores
    relation; no semantic interpretation or successful read is a premise.

    Only node payloads are decoded here: derived hash/hasParam columns do
    not participate in level denotation. This is a heap decoder/readback
    lemma, not an assertion that an x64 decoder routine has been executed. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaHandle
 AguaLArenaSchema AguaLArenaSchemas AguaLArenaTable AguaLArenaRelation
 AguaLArenaPairFields AguaLArenaPairFind AguaLArenaPairContracts
 AguaLArenaLevelGraph AguaLArenaLevelPhysical AguaLArenaLevelStores
 AguaLArenaNamePhysical AguaLArenaNameMemoryReadback
 AguaLArenaHandleBitOps AguaLArenaHandleNarrowEta.
Import X64Words AguaL AguaLArenaMemory AguaLArenaHandle AguaLArenaSchema
 AguaLArenaSchemas AguaLArenaTable AguaLArenaRelation AguaLArenaPairFields
 AguaLArenaPairFind AguaLArenaPairContracts AguaLArenaLevelGraph
 AguaLArenaLevelPhysical AguaLArenaLevelStores AguaLArenaNamePhysical
 AguaLArenaNameMemoryReadback AguaLArenaHandleBitOps AguaLArenaHandleNarrowEta.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaLevelPhysicalNodes.

Record LevelNodesTierObserved rows m t : Prop := MakeLevelNodesTierObserved {
 node_zero_count:U(count(constructorSchema CZero)m t)=Z.of_nat(List.length(nodes(zeroRows rows)));
 node_succ_count:U(count(constructorSchema CSucc)m t)=Z.of_nat(List.length(nodes(succRows rows)));
 node_max_count:U(count(constructorSchema CMax)m t)=Z.of_nat(List.length(nodes(maxRows rows)));
 node_imax_count:U(count(constructorSchema CIMax)m t)=Z.of_nat(List.length(nodes(imaxRows rows)));
 node_param_count:U(count(constructorSchema CParam)m t)=Z.of_nat(List.length(nodes(paramRows rows)));
 node_succ_record:forall i key,nth_error(nodes(succRows rows))(Z.to_nat(U i))=Some key ->
  field(constructorSchema CSucc)m t i(W 0)=key;
 node_max_record:forall i key,nth_error(nodes(maxRows rows))(Z.to_nat(U i))=Some key ->
  packedFieldLow(constructorSchema CMax)m t i=fst key /\
  packedFieldHigh(constructorSchema CMax)m t i=snd key;
 node_imax_record:forall i key,nth_error(nodes(imaxRows rows))(Z.to_nat(U i))=Some key ->
  packedFieldLow(constructorSchema CIMax)m t i=fst key /\
  packedFieldHigh(constructorSchema CIMax)m t i=snd key;
 node_param_record:forall i key,nth_error(nodes(paramRows rows))(Z.to_nat(U i))=Some key ->
  field(constructorSchema CParam)m t i(W 0)=key
}.
Definition LevelNodesObserved graph m :=
 negb(eqb(readWord m(tier0 1)(W 1))(W 0))=levelScratchOpen graph /\
 LevelNodesTierObserved(persistentLevels graph)m(W 0) /\
 LevelNodesTierObserved(scratchLevels graph)m(W 1).

Definition physicalLevelNode m t g i : option levelNode :=
 if g=?0 then if U i <? U(count(constructorSchema CZero)m t) then Some NodeZero else None
 else if g=?1 then if U i <? U(count(constructorSchema CSucc)m t) then
  Some(NodeSucc(field(constructorSchema CSucc)m t i(W 0))) else None
 else if g=?2 then if U i <? U(count(constructorSchema CMax)m t) then
  Some(NodeMax(packedFieldLow(constructorSchema CMax)m t i)
   (packedFieldHigh(constructorSchema CMax)m t i)) else None
 else if g=?3 then if U i <? U(count(constructorSchema CIMax)m t) then
  Some(NodeIMax(packedFieldLow(constructorSchema CIMax)m t i)
   (packedFieldHigh(constructorSchema CIMax)m t i)) else None
 else if g=?4 then if U i <? U(count(constructorSchema CParam)m t) then
  Some(NodeParam(field(constructorSchema CParam)m t i(W 0))) else None
 else None.

Definition physicalLevelView m h : option levelNode :=
 if U h <? hmodulus then
  let d:=@decode LevelKind h in
  if negb(isWide d) && ((tier d=?0) || negb(eqb(readWord m(tier0 1)(W 1))(W 0)))
  then physicalLevelNode m(W(tier d))(tag d)(W(index d)) else None
 else None.

Theorem level_stores_nodes_observed graph m :
 LevelStores graph m -> LevelNodesObserved graph m.
Proof.
 intros[Zero[[Succ _][[Max _][[IMax _]Param]]]].
 destruct Zero as[_[Flag[ZP[ZS _]]]].
 destruct Succ as[_[_[SP[SS _]]]].
 destruct Max as[_[_[MP[MS _]]]].
 destruct IMax as[_[_[IP[IS _]]]].
 destruct Param as[_[_[PP[PS _]]]].
 split;[exact Flag|split;constructor].
 - exact(proj1 ZP).
 - exact(proj1 SP).
 - exact(proj1 MP).
 - exact(proj1 IP).
 - exact(proj1 PP).
 - exact(proj1(proj2(proj2(proj2 SP)))).
 - exact(proj1(proj2(proj2(proj2 MP)))).
 - exact(proj1(proj2(proj2(proj2 IP)))).
 - exact(proj1(proj2(proj2(proj2 PP)))).
 - exact(proj1 ZS).
 - exact(proj1 SS).
 - exact(proj1 MS).
 - exact(proj1 IS).
 - exact(proj1 PS).
 - exact(proj1(proj2(proj2(proj2 SS)))).
 - exact(proj1(proj2(proj2(proj2 MS)))).
 - exact(proj1(proj2(proj2(proj2 IS)))).
 - exact(proj1(proj2(proj2(proj2 PS)))).
Qed.

Theorem level_nodes_observed_tier graph m t : LevelNodesObserved graph m -> U t<2 ->
 LevelNodesTierObserved(levelRowsAt graph(U t))m t.
Proof.
 Local Opaque U W.
 intros[_[P S]]Bound;destruct(tier_word_cases t Bound)as[E|E];subst t;[exact P|exact S].
Qed.

Theorem physical_level_node_readback rows m t g i : LevelNodesTierObserved rows m t ->
 physicalLevelNode m t g i=option_map fst(levelNodeAt rows g(Z.to_nat(U i))).
Proof.
 Local Opaque U W.
 intro Obs;unfold physicalLevelNode,levelNodeAt;destruct(g=?0).
 - destruct(nth_error(nodes(zeroRows rows))(Z.to_nat(U i)))as[a|]eqn:Row.
   + rewrite(name_record_live unit _ i a _ (node_zero_count rows m t Obs)Row);reflexivity.
   + rewrite(name_record_absent unit _ i _ (node_zero_count rows m t Obs)Row);reflexivity.
 - destruct(g=?1).
   + destruct(nth_error(nodes(succRows rows))(Z.to_nat(U i)))as[u|]eqn:Row.
     * rewrite(name_record_live word _ i u _ (node_succ_count rows m t Obs)Row),
        (node_succ_record rows m t Obs i u Row);reflexivity.
     * rewrite(name_record_absent word _ i _ (node_succ_count rows m t Obs)Row);reflexivity.
   + destruct(g=?2).
     * destruct(nth_error(nodes(maxRows rows))(Z.to_nat(U i)))as[[u v]|]eqn:Row.
       -- destruct(node_max_record rows m t Obs i(u,v)Row)as[Low High].
          rewrite(name_record_live (word*word) _ i(u,v) _ (node_max_count rows m t Obs)Row),Low,High;reflexivity.
       -- rewrite(name_record_absent (word*word) _ i _ (node_max_count rows m t Obs)Row);reflexivity.
     * destruct(g=?3).
       -- destruct(nth_error(nodes(imaxRows rows))(Z.to_nat(U i)))as[[u v]|]eqn:Row.
          ++ destruct(node_imax_record rows m t Obs i(u,v)Row)as[Low High].
             rewrite(name_record_live (word*word) _ i(u,v) _ (node_imax_count rows m t Obs)Row),Low,High;reflexivity.
          ++ rewrite(name_record_absent (word*word) _ i _ (node_imax_count rows m t Obs)Row);reflexivity.
       -- destruct(g=?4);[|reflexivity].
          destruct(nth_error(nodes(paramRows rows))(Z.to_nat(U i)))as[n|]eqn:Row.
          ++ rewrite(name_record_live word _ i n _ (node_param_count rows m t Obs)Row),
              (node_param_record rows m t Obs i n Row);reflexivity.
          ++ rewrite(name_record_absent word _ i _ (node_param_count rows m t Obs)Row);reflexivity.
Qed.

Theorem physical_level_view_readback graph m h : LevelNodesObserved graph m ->
 physicalLevelView m h=option_map fst(levelView graph h).
Proof.
 Local Opaque U W.
 intro Obs;unfold physicalLevelView,levelView;rewrite(proj1 Obs).
 destruct(U h <? hmodulus);[|reflexivity].
 destruct(isWide(@decode LevelKind h))eqn:Shape;cbn[negb andb];[reflexivity|].
 destruct((tier(@decode LevelKind h)=?0)||levelScratchOpen graph);[|reflexivity].
 destruct(narrow_field_bounds LevelKind(decode h)Shape)as[G[T I]].
 assert(TW:U(W(tier(@decode LevelKind h)))=tier(@decode LevelKind h)).
 { apply word_constant_value;unfold wordModulus;lia. }
 assert(IW:U(W(index(@decode LevelKind h)))=index(@decode LevelKind h)).
 { apply word_constant_value;unfold wordModulus;lia. }
 pose proof(level_nodes_observed_tier graph m(W(tier(@decode LevelKind h)))Obs ltac:(rewrite TW;lia))as Rows.
 rewrite TW in Rows;rewrite(physical_level_node_readback _ _ _ _ _ Rows),IW;reflexivity.
Qed.

Theorem physical_level_view_stores graph m h : LevelStores graph m ->
 physicalLevelView m h=option_map fst(levelView graph h).
Proof. intro Stores;apply physical_level_view_readback;apply level_stores_nodes_observed;exact Stores. Qed.

End AguaLArenaLevelPhysicalNodes.
Print Assumptions AguaLArenaLevelPhysicalNodes.level_stores_nodes_observed.
Print Assumptions AguaLArenaLevelPhysicalNodes.physical_level_node_readback.
Print Assumptions AguaLArenaLevelPhysicalNodes.physical_level_view_stores.
