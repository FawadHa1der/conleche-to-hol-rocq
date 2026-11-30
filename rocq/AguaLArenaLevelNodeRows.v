(** The existing complete level stores determine the actual record fields
    used by lv_node. This is a projection of stored rows, not an assumed
    recursive interpretation of the runtime reader. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaTable
 AguaLArenaRelation AguaLArenaPairFields AguaLArenaPairContracts AguaLArenaWordAppend AguaLArenaLevelGraph AguaLArenaLevelStores AguaLArenaLevelPhysical AguaLArenaLevelFreshRows
 AguaLArenaColumnWordRelation AguaLArenaColumnPackedRelation AguaLArenaExprViewProjection.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaTable
 AguaLArenaRelation AguaLArenaPairFields AguaLArenaPairContracts AguaLArenaWordAppend AguaLArenaLevelGraph AguaLArenaLevelStores AguaLArenaLevelPhysical AguaLArenaLevelFreshRows
 AguaLArenaColumnWordRelation AguaLArenaColumnPackedRelation AguaLArenaExprViewProjection.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaLevelNodeRows.
Definition LevelStoredPayload m t i node:=match node with
 |NodeZero=>True
 |NodeSucc child=>field(constructorSchema CSucc)m t i(W 0)=child
 |NodeMax lhs rhs=>packedFieldLow(constructorSchema CMax)m t i=lhs/\packedFieldHigh(constructorSchema CMax)m t i=rhs
 |NodeIMax lhs rhs=>packedFieldLow(constructorSchema CIMax)m t i=lhs/\packedFieldHigh(constructorSchema CIMax)m t i=rhs
 |NodeParam name=>field(constructorSchema CParam)m t i(W 0)=name end.
Local Opaque U W.
Theorem stored_selected_row A D kind schema eq R hash key m opened persistent scratch tier index value:
 StoreRelation A D kind schema eq R hash key m opened persistent scratch->U tier<2->
 nth_error(nodes(if U tier=?0 then persistent else scratch))(Z.to_nat(U index))=Some value->R m tier index value.
Proof.
 intros[_[_[P[S G]]]]Bound Row;destruct(tier_word_cases tier Bound)as[Same|Same];subst tier.
 - change(nth_error(nodes persistent)(Z.to_nat(U index))=Some value)in Row.
   exact(proj1(proj2(proj2(proj2 P)))index value Row).
 - change(nth_error(nodes scratch)(Z.to_nat(U index))=Some value)in Row.
   exact(proj1(proj2(proj2(proj2 S)))index value Row).
Qed.
Theorem level_node_stored_fields graph m tier index tag node datum:
 LevelStores graph m->U tier<2->levelNodeAt(levelRowsAt graph(U tier))tag(Z.to_nat(U index))=Some(node,datum)->
 tag=levelNodeTag node/\LevelStoredPayload m tier index node.
Proof.
 intros[Zero[[Succ SuccColumns][[Max MaxColumns][[IMax IMaxColumns]Param]]]]Tier View.
 unfold levelNodeAt in View.
 destruct(tag=?0)eqn:ZeroTag.
 - apply Z.eqb_eq in ZeroTag;subst tag.
   destruct(nth_error(nodes(zeroRows(levelRowsAt graph(U tier))))(Z.to_nat(U index)));[|discriminate].
   injection View as Node Datum;subst node datum;split;[reflexivity|exact I].
 - destruct(tag=?1)eqn:SuccTag.
   + apply Z.eqb_eq in SuccTag;subst tag.
     destruct(nth_error(nodes(succRows(levelRowsAt graph(U tier))))(Z.to_nat(U index)))as[child|]eqn:Row;[|discriminate].
     injection View as Node Datum;subst node datum;split;[reflexivity|].
     apply(stored_selected_row _ _ _ _ _ _ _ _ _ _ _ _ tier index child Succ Tier).
     unfold levelRowsAt in Row;destruct(U tier=?0);exact Row.
   + destruct(tag=?2)eqn:MaxTag.
     * apply Z.eqb_eq in MaxTag;subst tag.
       destruct(nth_error(nodes(maxRows(levelRowsAt graph(U tier))))(Z.to_nat(U index)))as[[left right]|]eqn:Row;[|discriminate].
       injection View as Node Datum;subst node datum;split;[reflexivity|].
       apply(stored_selected_row _ _ _ _ _ _ _ _ _ _ _ _ tier index(left,right)Max Tier).
       unfold levelRowsAt in Row;destruct(U tier=?0);exact Row.
     * destruct(tag=?3)eqn:IMaxTag.
       -- apply Z.eqb_eq in IMaxTag;subst tag.
          destruct(nth_error(nodes(imaxRows(levelRowsAt graph(U tier))))(Z.to_nat(U index)))as[[left right]|]eqn:Row;[|discriminate].
          injection View as Node Datum;subst node datum;split;[reflexivity|].
          apply(stored_selected_row _ _ _ _ _ _ _ _ _ _ _ _ tier index(left,right)IMax Tier).
          unfold levelRowsAt in Row;destruct(U tier=?0);exact Row.
       -- destruct(tag=?4)eqn:ParamTag;[|discriminate].
          apply Z.eqb_eq in ParamTag;subst tag.
          destruct(nth_error(nodes(paramRows(levelRowsAt graph(U tier))))(Z.to_nat(U index)))as[name|]eqn:Row;[|discriminate].
          injection View as Node Datum;subst node datum;split;[reflexivity|].
          apply(stored_selected_row _ _ _ _ _ _ _ _ _ _ _ _ tier index name Param Tier).
          unfold levelRowsAt in Row;destruct(U tier=?0);exact Row.
Qed.
End AguaLArenaLevelNodeRows.
Print Assumptions AguaLArenaLevelNodeRows.level_node_stored_fields.
