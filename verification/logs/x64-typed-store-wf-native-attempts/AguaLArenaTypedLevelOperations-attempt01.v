(** Concrete pinned LTables.find?/sizeOf and LStore.derOfView/find?/capOK
    from ConRon/Arena/Store.lean:558-574,635-652,683-685. The five complete
    typed tables keep nodes, derived columns and cons lookup separate.
    Probes use constructor-specific exact typed keys, persistent first.

    Level hash derivation uses the SAME explicit nameMixHash primitive as
    the nested name store: 1 for zero, tags 3/5/7 for level constructors,
    and tag 11 mixed with actual nested name derived data for parameters.
    The complete LDer hash/flag record is retained. No dummy hash or native
    hash realization is supplied. This is not an implementation of the
    level interner or a proof of physical constructor execution. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat ZArith.ZArith.
From ConLeche Require Import X64Words AguaLArenaHandle AguaLArenaTable
 AguaLArenaUniverseListTables AguaLArenaTypedNameLevelStore
 AguaLArenaTypedNameOperations AguaLArenaTypedNameRank AguaLArenaTypedLevelRank.
Import ListNotations X64Words AguaLArenaHandle AguaLArenaTable
 AguaLArenaUniverseListTables AguaLArenaTypedNameLevelStore
 AguaLArenaTypedNameOperations AguaLArenaTypedNameRank AguaLArenaTypedLevelRank.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaTypedLevelOperations.

Definition lHandleEq (u v:handle LevelKind) : bool := Z.eqb(value u)(value v).
Definition lPairEq (a b:handle LevelKind * handle LevelKind) : bool :=
 lHandleEq(fst a)(fst b) && lHandleEq(snd a)(snd b).

Theorem l_handle_eq_law : EqbLaw lHandleEq.
Proof.
 intros u v;unfold lHandleEq;rewrite Z.eqb_eq;split;
 [apply value_injective|intro Same;subst v;reflexivity].
Qed.
Theorem l_pair_eq_law : EqbLaw lPairEq.
Proof.
 intros[u v][u' v'];unfold lPairEq;cbn[fst snd].
 rewrite Bool.andb_true_iff,(l_handle_eq_law u u'),(l_handle_eq_law v v').
 split;[intros[-> ->];reflexivity|intro Same;inversion Same;auto].
Qed.

Definition lTableFind (tb:LTables) (v:LNodeView) : option(handle LevelKind) :=
 match v with
 | LZeroView=>find(fun _ _ : unit=>true)(lZeros tb)tt
 | LSuccView u=>find lHandleEq(lSuccs tb)u
 | LMaxView u v=>find lPairEq(lMaxs tb)(u,v)
 | LIMaxView u v=>find lPairEq(lIMaxs tb)(u,v)
 | LParamView n=>find nParentEq(lParams tb)n
 end.
Definition lTableSizeOf (tb:LTables) (v:LNodeView) : nat := match v with
 | LZeroView=>List.length(nodes(lZeros tb))
 | LSuccView _=>List.length(nodes(lSuccs tb))
 | LMaxView _ _=>List.length(nodes(lMaxs tb))
 | LIMaxView _ _=>List.length(nodes(lIMaxs tb))
 | LParamView _=>List.length(nodes(lParams tb))
 end.

Definition lStoreDerOfView (hashes:NameHashPrimitives) (st:LStore) (v:LNodeView) : LDer :=
 match v with
 | LZeroView=>LevelDerived(W 1)false
 | LSuccView u=>LevelDerived
   (nameMixHash hashes(W 3)(levelHash(lStoreDerived st u)))
   (levelHasParameter(lStoreDerived st u))
 | LMaxView u v=>LevelDerived
   (nameMixHash hashes(W 5)(nameMixHash hashes
    (levelHash(lStoreDerived st u))(levelHash(lStoreDerived st v))))
   (levelHasParameter(lStoreDerived st u) || levelHasParameter(lStoreDerived st v))
 | LIMaxView u v=>LevelDerived
   (nameMixHash hashes(W 7)(nameMixHash hashes
    (levelHash(lStoreDerived st u))(levelHash(lStoreDerived st v))))
   (levelHasParameter(lStoreDerived st u) || levelHasParameter(lStoreDerived st v))
 | LParamView n=>LevelDerived(nameMixHash hashes(W 11)(nStoreDerived(lNames st)n))true
 end.

Definition lStoreFind (st:LStore) (v:LNodeView) : option(handle LevelKind) :=
 match lTableFind(lPers st)v with
 | Some h=>Some h
 | None=>if lScratchOn st then lTableFind(lScr st)v else None
 end.

(** Exact Z embedding of the source Nat bound Idx.idxCap = 2^26. *)
Definition levelIndexCap : Z := 67108864.
Definition lStoreCapOK (st:LStore) (v:LNodeView) : Prop :=
 Z.of_nat(lTableSizeOf(if lScratchOn st then lScr st else lPers st)v)<levelIndexCap.

Definition LTablesSized (tb:LTables) : Prop :=
 List.length(derived(lZeros tb))=List.length(nodes(lZeros tb)) /\
 List.length(derived(lSuccs tb))=List.length(nodes(lSuccs tb)) /\
 List.length(derived(lMaxs tb))=List.length(nodes(lMaxs tb)) /\
 List.length(derived(lIMaxs tb))=List.length(nodes(lIMaxs tb)) /\
 List.length(derived(lParams tb))=List.length(nodes(lParams tb)).

Theorem l_table_find_empty v : lTableFind lTablesEmpty v=None.
Proof. destruct v;reflexivity. Qed.
Theorem l_table_size_empty v : lTableSizeOf lTablesEmpty v=0%nat.
Proof. destruct v;reflexivity. Qed.
Theorem l_tables_sized_empty : LTablesSized lTablesEmpty.
Proof. repeat split;reflexivity. Qed.
Theorem l_store_find_empty v : lStoreFind lStoreEmpty v=None.
Proof. unfold lStoreFind;rewrite l_table_find_empty;reflexivity. Qed.

Theorem l_store_find_persistent st v h :
 lTableFind(lPers st)v=Some h -> lStoreFind st v=Some h.
Proof. intro Hit;unfold lStoreFind;rewrite Hit;reflexivity. Qed.
Theorem l_store_find_scratch st v h :
 lTableFind(lPers st)v=None -> lScratchOn st=true -> lTableFind(lScr st)v=Some h ->
 lStoreFind st v=Some h.
Proof. intros Miss On Hit;unfold lStoreFind;rewrite Miss,On,Hit;reflexivity. Qed.
Theorem l_store_find_closed_miss st v :
 lTableFind(lPers st)v=None -> lScratchOn st=false -> lStoreFind st v=None.
Proof. intros Miss Off;unfold lStoreFind;rewrite Miss,Off;reflexivity. Qed.

Theorem l_der_of_view_zero hashes st :
 lStoreDerOfView hashes st LZeroView=LevelDerived(W 1)false.
Proof. reflexivity. Qed.
Theorem l_der_of_view_parameter hashes st n :
 lStoreDerOfView hashes st(LParamView n)=
 LevelDerived(nameMixHash hashes(W 11)(nStoreDerived(lNames st)n))true.
Proof. reflexivity. Qed.
Theorem l_der_of_view_flag_independent hashes hashes' st v :
 levelHasParameter(lStoreDerOfView hashes st v)=levelHasParameter(lStoreDerOfView hashes' st v).
Proof. destruct v;reflexivity. Qed.

Theorem l_derived_reset_persistent st on h : persistent h=true ->
 lStoreDerived(lResetScratch st on)h=lStoreDerived st h.
Proof.
 intro Pers;unfold lStoreDerived,lResetScratch;cbn[lPers lScr lScratchOn].
 rewrite Pers;reflexivity.
Qed.
Theorem l_derived_enable_persistent st h : persistent h=true ->
 lStoreDerived(lEnableScratch st)h=lStoreDerived st h.
Proof. exact(l_derived_reset_persistent st true h). Qed.
Theorem l_derived_drop_persistent st h : persistent h=true ->
 lStoreDerived(lDropScratch st)h=lStoreDerived st h.
Proof. exact(l_derived_reset_persistent st false h). Qed.

Theorem l_der_of_view_congr hashes st st' v :
 (forall c,In c(lChildren v)->lStoreDerived st' c=lStoreDerived st c) ->
 (forall n,In n(lNameChildren v)->nStoreDerived(lNames st')n=nStoreDerived(lNames st)n) ->
 lStoreDerOfView hashes st' v=lStoreDerOfView hashes st v.
Proof.
 intros Children Names;destruct v as[|u|u v|u v|n];cbn[lStoreDerOfView];[reflexivity| | | |].
 - rewrite(Children u(or_introl eq_refl));reflexivity.
 - rewrite(Children u(or_introl eq_refl)),(Children v(or_intror(or_introl eq_refl)));reflexivity.
 - rewrite(Children u(or_introl eq_refl)),(Children v(or_intror(or_introl eq_refl)));reflexivity.
 - rewrite(Names n(or_introl eq_refl));reflexivity.
Qed.

Theorem l_find_reset st on v : lStoreFind(lResetScratch st on)v=lTableFind(lPers st)v.
Proof.
 unfold lStoreFind,lResetScratch;cbn[lPers lScr lScratchOn].
 destruct(lTableFind(lPers st)v);[reflexivity|].
 destruct on;[apply l_table_find_empty|reflexivity].
Qed.
Theorem l_find_enable st v : lStoreFind(lEnableScratch st)v=lTableFind(lPers st)v.
Proof. exact(l_find_reset st true v). Qed.
Theorem l_find_drop st v : lStoreFind(lDropScratch st)v=lTableFind(lPers st)v.
Proof. exact(l_find_reset st false v). Qed.

End AguaLArenaTypedLevelOperations.
Print Assumptions AguaLArenaTypedLevelOperations.l_handle_eq_law.
Print Assumptions AguaLArenaTypedLevelOperations.l_pair_eq_law.
Print Assumptions AguaLArenaTypedLevelOperations.l_der_of_view_flag_independent.
Print Assumptions AguaLArenaTypedLevelOperations.l_der_of_view_congr.
Print Assumptions AguaLArenaTypedLevelOperations.l_find_reset.
