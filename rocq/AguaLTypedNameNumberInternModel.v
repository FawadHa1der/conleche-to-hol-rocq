(** Numeric allocation capacity and exact post-store model. Strict room is
    derived from the REAL resulting numeric tier: its length is the old
    length plus one and the physical store relation bounds that new length.
    No supplied free-space or poststate-correctness oracle is introduced.
    The post-store premise of the helper is supplied by actual successful
    push execution in the later execution/actual modules. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
 AguaLArenaTable AguaLArenaRelation AguaLArenaNameGraph AguaLArenaNameGraphAppend
 AguaLArenaNamePhysical AguaLArenaNameFreshView AguaLArenaNameStores AguaLArenaNumberFreshDenotation
 AguaLArenaTypedNameLevelStore AguaLArenaTypedNameOperations AguaLArenaTypedNameProjection
 AguaLArenaTypedNameWF AguaLArenaTypedNameInternTables AguaLArenaTypedNameInternAppend
 AguaLArenaTypedNameIntern AguaLArenaTypedNameNumberKeys AguaLArenaTypedNameNumberProjection
 AguaLTypedNameNumberFind.
Import ListNotations X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
 AguaLArenaTable AguaLArenaRelation AguaLArenaNameGraph AguaLArenaNameGraphAppend
 AguaLArenaNamePhysical AguaLArenaNameFreshView AguaLArenaNameStores AguaLArenaNumberFreshDenotation
 AguaLArenaTypedNameLevelStore AguaLArenaTypedNameOperations AguaLArenaTypedNameProjection
 AguaLArenaTypedNameWF AguaLArenaTypedNameInternTables AguaLArenaTypedNameInternAppend
 AguaLArenaTypedNameIntern AguaLArenaTypedNameNumberKeys AguaLArenaTypedNameNumberProjection
 AguaLTypedNameNumberFind.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLTypedNameNumberInternModel.

Definition numberQuery parent num := NNumber parent(Z.to_nat(U num)).
Definition numberInternAfter hashes st parent num := fst(nStoreIntern hashes st(numberQuery parent num)).
Definition numberInternHandle hashes st parent num := snd(nStoreIntern hashes st(numberQuery parent num)).

Theorem number_after_strict_capacity graph m mf scratch pre num dd :
 NameStores(numberAfter graph m scratch pre num dd)mf ->
 Z.of_nat(List.length(nodes(numRows(nameSelectedRows graph scratch))))<nameIndexCap.
Proof.
 intros[_[_[_ Store]]].
 destruct Store as[_[_[P[S _]]]].
 destruct P as[_[PC _]],S as[_[SC _]].
 destruct scratch.
 - change(Z.of_nat(List.length(nodes(numRows(scratchNames graph))++[(pre,num)]))<=67108864)in SC.
   rewrite app_length in SC;cbn[List.length]in SC.
   change(Z.of_nat(List.length(nodes(numRows(scratchNames graph))))<nameIndexCap).
   unfold nameIndexCap;lia.
 - change(Z.of_nat(List.length(nodes(numRows(persistentNames graph))++[(pre,num)]))<=67108864)in PC.
   rewrite app_length in PC;cbn[List.length]in PC.
   change(Z.of_nat(List.length(nodes(numRows(persistentNames graph))))<nameIndexCap).
   unfold nameIndexCap;lia.
Qed.

Theorem number_typed_count st m scratch parent num : NameStores(nStoreGraph st)m ->
 count(constructorSchema CNum)m(nameTierWord scratch)=
 W(Z.of_nat(nTableSizeOf(numberTypedTier st scratch)(numberQuery parent num))).
Proof.
 intros[[_[P S]]_].
 assert(Count:U(count(constructorSchema CNum)m(nameTierWord scratch))=
  Z.of_nat(List.length(nodes(numRows(nTablesWords(numberTypedTier st scratch)))))).
 { destruct scratch;[exact(num_count _ _ _ S)|exact(num_count _ _ _ P)]. }
 rewrite(number_rows_size_projection(numberTypedTier st scratch)parent(Z.to_nat(U num)))in Count.
 rewrite <-(W_U(count(constructorSchema CNum)m(nameTierWord scratch))).
 f_equal;exact Count.
Qed.

Theorem number_after_typed_capacity st m mf parent num dd :
 NameStores(numberAfter(nStoreGraph st)m(nScratchOn st)(encode parent)num dd)mf ->
 nStoreCapOK st(numberQuery parent num).
Proof.
 intro Post;pose proof(number_after_strict_capacity(nStoreGraph st)m mf(nScratchOn st)
  (encode parent)num dd Post)as Cap.
 unfold nStoreCapOK;destruct(nScratchOn st).
 - change(Z.of_nat(List.length(nodes(numRows(nTablesWords(nScr st)))))<nameIndexCap)in Cap.
   rewrite(number_rows_size_projection(nScr st)parent(Z.to_nat(U num)))in Cap;exact Cap.
 - change(Z.of_nat(List.length(nodes(numRows(nTablesWords(nPers st)))))<nameIndexCap)in Cap.
   rewrite(number_rows_size_projection(nPers st)parent(Z.to_nat(U num)))in Cap;exact Cap.
Qed.

Theorem number_selected_fresh_word st m parent num :
 NameStores(nStoreGraph st)m -> nStoreCapOK st(numberQuery parent num) ->
 makeHandle(constructorSchema CNum)(nameTierWord(nScratchOn st))
  (count(constructorSchema CNum)m(nameTierWord(nScratchOn st)))=
 encode(nStoreFresh st(numberQuery parent num)).
Proof.
 intros Stores Cap;rewrite(number_typed_count st m(nScratchOn st)parent num Stores).
 unfold nStoreFresh,nSelected,numberTypedTier,numberQuery,nStoreCapOK in *.
 destruct(nScratchOn st).
 - exact(number_fresh_word(nScr st)parent(Z.to_nat(U num))(HW 1)ltac:(rewrite HU_HW;split;reflexivity)Cap).
 - exact(number_fresh_word(nPers st)parent(Z.to_nat(U num))(HW 0)ltac:(rewrite HU_HW;split;reflexivity)Cap).
Qed.

Theorem number_after_typed_projection hashes st rank m parent num :
 NWFAt hashes st rank -> NStoreNumbersFit st -> NameStores(nStoreGraph st)m ->
 nStoreCapOK st(numberQuery parent num) ->
 numberAfter(nStoreGraph st)m(nScratchOn st)(encode parent)num
  (nStoreDerOfView hashes st(numberQuery parent num))=
 nStoreGraph(nStoreAppend hashes st(numberQuery parent num)).
Proof.
 intros WF Fits Stores Cap;unfold numberAfter.
 rewrite(number_selected_fresh_word st m parent num Stores Cap),decode_encode.
 pose proof(number_append_projection hashes st rank parent(Z.to_nat(U num))
  WF Fits(word_number_fits num))as Projection.
 rewrite word_number_encode in Projection;symmetry;exact Projection.
Qed.

End AguaLTypedNameNumberInternModel.
Print Assumptions AguaLTypedNameNumberInternModel.number_after_strict_capacity.
Print Assumptions AguaLTypedNameNumberInternModel.number_after_typed_capacity.
Print Assumptions AguaLTypedNameNumberInternModel.number_selected_fresh_word.
Print Assumptions AguaLTypedNameNumberInternModel.number_after_typed_projection.
