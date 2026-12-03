(** Source-only allocation model for the pinned string-name table.
    Capacity is obtained from the actual enlarged physical tier, and the
    exact fresh word/post graph then agrees with the concrete typed append.
    The capacity helper's post-store fact is discharged by actual push
    execution in the companion module; it is not an endpoint premise.
    Derived source hashes and physical FNV fingerprints remain distinct. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
 AguaLArenaTable AguaLArenaRelation AguaLArenaNameGraph AguaLArenaNameGraphAppend
 AguaLArenaNamePhysical AguaLArenaNameFreshView AguaLArenaNameStores AguaLArenaStringFreshDenotation
 AguaLArenaTypedNameLevelStore AguaLArenaTypedNameOperations AguaLArenaTypedNameProjection
 AguaLArenaTypedNameInternTables AguaLArenaTypedNameInternAppend AguaLArenaTypedNameIntern
 AguaLTypedNameStringProjection.
Import ListNotations X64Words AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
 AguaLArenaTable AguaLArenaRelation AguaLArenaNameGraph AguaLArenaNameGraphAppend
 AguaLArenaNamePhysical AguaLArenaNameFreshView AguaLArenaNameStores AguaLArenaStringFreshDenotation
 AguaLArenaTypedNameLevelStore AguaLArenaTypedNameOperations AguaLArenaTypedNameProjection
 AguaLArenaTypedNameInternTables AguaLArenaTypedNameInternAppend AguaLArenaTypedNameIntern
 AguaLTypedNameStringProjection.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLTypedNameStringInternModel.

Theorem string_after_strict_capacity graph m mf scratch pre payload dd :
 NameStores(stringAfter graph m scratch pre payload dd)mf ->
 Z.of_nat(List.length(nodes(strRows(nameSelectedRows graph scratch))))<nameIndexCap.
Proof.
 intros[_[_[Store _]]].
 destruct Store as[_[_[P[S _]]]].
 destruct P as[_[PC _]],S as[_[SC _]].
 destruct scratch.
 - change(Z.of_nat(List.length(nodes(strRows(scratchNames graph))++[(pre,payload)]))<=67108864)in SC.
   rewrite app_length in SC;cbn[List.length]in SC.
   change(Z.of_nat(List.length(nodes(strRows(scratchNames graph))))<nameIndexCap).
   unfold nameIndexCap;lia.
 - change(Z.of_nat(List.length(nodes(strRows(persistentNames graph))++[(pre,payload)]))<=67108864)in PC.
   rewrite app_length in PC;cbn[List.length]in PC.
   change(Z.of_nat(List.length(nodes(strRows(persistentNames graph))))<nameIndexCap).
   unfold nameIndexCap;lia.
Qed.

Theorem string_typed_count st m scratch parent payload : NameStores(nStoreGraph st)m ->
 count(constructorSchema CStr)m(nameTierWord scratch)=
 W(Z.of_nat(nTableSizeOf(stringTypedTier st scratch)(NString parent payload))).
Proof.
 intros[[_[P S]]_].
 assert(Count:U(count(constructorSchema CStr)m(nameTierWord scratch))=
  Z.of_nat(List.length(nodes(strRows(nTablesWords(stringTypedTier st scratch)))))).
 { destruct scratch;[exact(str_count _ _ _ S)|exact(str_count _ _ _ P)]. }
 rewrite(string_rows_size_projection(stringTypedTier st scratch)parent payload)in Count.
 rewrite <-(W_U(count(constructorSchema CStr)m(nameTierWord scratch))).
 f_equal;exact Count.
Qed.

Theorem string_after_typed_capacity st m mf parent payload dd :
 NameStores(stringAfter(nStoreGraph st)m(nScratchOn st)(encode parent)payload dd)mf ->
 nStoreCapOK st(NString parent payload).
Proof.
 intro Post;pose proof(string_after_strict_capacity(nStoreGraph st)m mf(nScratchOn st)
  (encode parent)payload dd Post)as Cap.
 unfold nStoreCapOK;destruct(nScratchOn st).
 - change(Z.of_nat(List.length(nodes(strRows(nTablesWords(nScr st)))))<nameIndexCap)in Cap.
   rewrite(string_rows_size_projection(nScr st)parent payload)in Cap;exact Cap.
 - change(Z.of_nat(List.length(nodes(strRows(nTablesWords(nPers st)))))<nameIndexCap)in Cap.
   rewrite(string_rows_size_projection(nPers st)parent payload)in Cap;exact Cap.
Qed.

Theorem string_selected_fresh_word st m parent payload :
 NameStores(nStoreGraph st)m -> nStoreCapOK st(NString parent payload) ->
 makeHandle(constructorSchema CStr)(nameTierWord(nScratchOn st))
  (count(constructorSchema CStr)m(nameTierWord(nScratchOn st)))=
 encode(nStoreFresh st(NString parent payload)).
Proof.
 intros Stores Cap;rewrite(string_typed_count st m(nScratchOn st)parent payload Stores).
 unfold nStoreFresh,nSelected,stringTypedTier,nStoreCapOK in *.
 destruct(nScratchOn st).
 - exact(string_fresh_word(nScr st)parent payload(HW 1)ltac:(change(0<=1<2);lia)Cap).
 - exact(string_fresh_word(nPers st)parent payload(HW 0)ltac:(change(0<=0<2);lia)Cap).
Qed.

Theorem string_after_typed_projection hashes st m parent payload :
 NameStores(nStoreGraph st)m -> nStoreCapOK st(NString parent payload) ->
 stringAfter(nStoreGraph st)m(nScratchOn st)(encode parent)payload
  (nStoreDerOfView hashes st(NString parent payload))=
 nStoreGraph(nStoreAppend hashes st(NString parent payload)).
Proof.
 intros Stores Cap;unfold stringAfter.
 rewrite(string_selected_fresh_word st m parent payload Stores Cap),decode_encode.
 symmetry;apply string_append_projection.
Qed.

Theorem string_append_numbers_fit hashes st parent payload :
 NStoreNumbersFit st -> NStoreNumbersFit(nStoreAppend hashes st(NString parent payload)).
Proof.
 intros[P S];unfold NStoreNumbersFit,nStoreAppend;
 cbn[nPers nScr];destruct(nScratchOn st);split;assumption.
Qed.

Theorem string_intern_numbers_fit hashes st parent payload :
 NStoreNumbersFit st -> NStoreNumbersFit(fst(nStoreIntern hashes st(NString parent payload))).
Proof.
 intro Fits;rewrite n_intern_find_equation;destruct(nStoreFind st(NString parent payload));
 cbn[fst];[exact Fits|apply string_append_numbers_fit;exact Fits].
Qed.

Theorem string_checked_numbers_fit hashes st parent payload h st' :
 NStoreNumbersFit st -> nStoreInternChecked hashes st(NString parent payload)=Some(h,st') ->
 NStoreNumbersFit st'.
Proof.
 intros Fits Checked;destruct(n_checked_result hashes st(NString parent payload)h st' Checked)
  as[Intern Cap].
 pose proof(string_intern_numbers_fit hashes st parent payload Fits)as After.
 rewrite Intern in After;exact After.
Qed.

End AguaLTypedNameStringInternModel.
Print Assumptions AguaLTypedNameStringInternModel.string_after_strict_capacity.
Print Assumptions AguaLTypedNameStringInternModel.string_after_typed_projection.
Print Assumptions AguaLTypedNameStringInternModel.string_checked_numbers_fit.
