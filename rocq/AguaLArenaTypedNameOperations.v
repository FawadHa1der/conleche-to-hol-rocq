(** Concrete pinned NTables.find?/sizeOf and NStore.derOfView/find?/capOK
    from ConRon/Arena/Store.lean:403-419,469-483,517-519. Lookup uses the
    separate cons entries of each complete typed table, persistent first.
    Numeric keys use exact Nat equality; no Nat-to-word injectivity is used.

    Name strings follow the existing UTF-8 byte-list representation. Its
    correspondence with valid Lean String, and realization of the three
    source hash primitives, remain explicit boundaries. In particular hash
    Nat receives the original unbounded natural number, not a truncated word.
    These operations do not implement or claim a complete name interner. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat ZArith.ZArith.
From ConLeche Require Import X64Words AguaLArenaHandle AguaLArenaTable
 AguaLArenaTypedNameLevelStore AguaLArenaNameGraphAppend AguaLArenaTypedNameRank.
Import ListNotations X64Words AguaLArenaHandle AguaLArenaTable
 AguaLArenaTypedNameLevelStore AguaLArenaNameGraphAppend AguaLArenaTypedNameRank.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaTypedNameOperations.

Definition nParentEq (p q:handle NameKind) : bool := Z.eqb(value p)(value q).
Definition nStringKeyEq (a b:handle NameKind * list nat) : bool :=
 nParentEq(fst a)(fst b) && nameComponentEq(snd a)(snd b).
Definition nNumberKeyEq (a b:handle NameKind * nat) : bool :=
 nParentEq(fst a)(fst b) && Nat.eqb(snd a)(snd b).

Theorem n_parent_eq_law : EqbLaw nParentEq.
Proof.
 intros p q;unfold nParentEq;rewrite Z.eqb_eq;split;
 [apply value_injective|intro Same;subst q;reflexivity].
Qed.
Theorem n_string_key_eq_law : EqbLaw nStringKeyEq.
Proof.
 intros[p bytes][q bytes'];unfold nStringKeyEq;cbn[fst snd].
 rewrite Bool.andb_true_iff,(n_parent_eq_law p q),(name_component_eq bytes bytes').
 split;[intros[-> ->];reflexivity|intro Same;inversion Same;auto].
Qed.
Theorem n_number_key_eq_law : EqbLaw nNumberKeyEq.
Proof.
 intros[p number][q number'];unfold nNumberKeyEq;cbn[fst snd].
 rewrite Bool.andb_true_iff,(n_parent_eq_law p q),Nat.eqb_eq.
 split;[intros[-> ->];reflexivity|intro Same;inversion Same;auto].
Qed.

Definition nTableFind (tb:NTables) (v:NNodeView) : option(handle NameKind) :=
 match v with
 | NAnonymous=>find(fun _ _ : unit=>true)(nAnons tb)tt
 | NString p bytes=>find nStringKeyEq(nStrs tb)(p,bytes)
 | NNumber p number=>find nNumberKeyEq(nNums tb)(p,number)
 end.
Definition nTableSizeOf (tb:NTables) (v:NNodeView) : nat := match v with
 | NAnonymous=>List.length(nodes(nAnons tb))
 | NString _ _=>List.length(nodes(nStrs tb))
 | NNumber _ _=>List.length(nodes(nNums tb))
 end.

Record NameHashPrimitives := MakeNameHashPrimitives {
 nameMixHash:word->word->word;
 nameStringHash:list nat->word;
 nameNatHash:nat->word
}.

Definition nStoreDerOfView (hashes:NameHashPrimitives) (st:NStore) (v:NNodeView) : word :=
 match v with
 | NAnonymous=>W 1723
 | NString p bytes=>nameMixHash hashes
   (nameMixHash hashes(W 1)(nStoreDerived st p))(nameStringHash hashes bytes)
 | NNumber p number=>nameMixHash hashes
   (nameMixHash hashes(W 2)(nStoreDerived st p))(nameNatHash hashes number)
 end.

Definition nStoreFind (st:NStore) (v:NNodeView) : option(handle NameKind) :=
 match nTableFind(nPers st)v with
 | Some h=>Some h
 | None=>if nScratchOn st then nTableFind(nScr st)v else None
 end.

(** Idx.idxCap is the natural number 2^26. Sizes remain unbounded Nat;
    their order-embedding into Z states the exact same bound without a
    potentially huge unary Nat constant in subsequent kernel reduction. *)
Definition nameIndexCap : Z := 67108864.
Definition nStoreCapOK (st:NStore) (v:NNodeView) : Prop :=
 Z.of_nat(nTableSizeOf(if nScratchOn st then nScr st else nPers st)v)<nameIndexCap.

Definition NTablesSized (tb:NTables) : Prop :=
 List.length(derived(nAnons tb))=List.length(nodes(nAnons tb)) /\
 List.length(derived(nStrs tb))=List.length(nodes(nStrs tb)) /\
 List.length(derived(nNums tb))=List.length(nodes(nNums tb)).

Theorem n_table_find_empty v : nTableFind nTablesEmpty v=None.
Proof. destruct v;reflexivity. Qed.
Theorem n_table_size_empty v : nTableSizeOf nTablesEmpty v=0%nat.
Proof. destruct v;reflexivity. Qed.
Theorem n_tables_sized_empty : NTablesSized nTablesEmpty.
Proof. repeat split;reflexivity. Qed.
Theorem n_store_find_empty v : nStoreFind nStoreEmpty v=None.
Proof. unfold nStoreFind;rewrite n_table_find_empty;reflexivity. Qed.

Theorem n_store_find_persistent st v h :
 nTableFind(nPers st)v=Some h -> nStoreFind st v=Some h.
Proof. intro Hit;unfold nStoreFind;rewrite Hit;reflexivity. Qed.
Theorem n_store_find_scratch st v h :
 nTableFind(nPers st)v=None -> nScratchOn st=true -> nTableFind(nScr st)v=Some h ->
 nStoreFind st v=Some h.
Proof. intros Miss On Hit;unfold nStoreFind;rewrite Miss,On,Hit;reflexivity. Qed.
Theorem n_store_find_closed_miss st v :
 nTableFind(nPers st)v=None -> nScratchOn st=false -> nStoreFind st v=None.
Proof. intros Miss Off;unfold nStoreFind;rewrite Miss,Off;reflexivity. Qed.

Theorem n_derived_reset_persistent st on h : persistent h=true ->
 nStoreDerived(nResetScratch st on)h=nStoreDerived st h.
Proof.
 intro Pers;unfold nStoreDerived,nResetScratch;cbn[nPers nScr nScratchOn].
 rewrite Pers;reflexivity.
Qed.
Theorem n_derived_enable_persistent st h : persistent h=true ->
 nStoreDerived(nEnableScratch st)h=nStoreDerived st h.
Proof. exact(n_derived_reset_persistent st true h). Qed.
Theorem n_derived_drop_persistent st h : persistent h=true ->
 nStoreDerived(nDropScratch st)h=nStoreDerived st h.
Proof. exact(n_derived_reset_persistent st false h). Qed.

Theorem n_der_of_view_congr hashes st st' v :
 (forall c,In c(nChildren v)->nStoreDerived st' c=nStoreDerived st c) ->
 nStoreDerOfView hashes st' v=nStoreDerOfView hashes st v.
Proof.
 intro Children;destruct v as[|p bytes|p number];cbn[nStoreDerOfView];[reflexivity| |];
 rewrite(Children p(or_introl eq_refl));reflexivity.
Qed.

Theorem n_find_reset st on v : nStoreFind(nResetScratch st on)v=nTableFind(nPers st)v.
Proof.
 unfold nStoreFind,nResetScratch;cbn[nPers nScr nScratchOn].
 destruct(nTableFind(nPers st)v);[reflexivity|].
 destruct on;[apply n_table_find_empty|reflexivity].
Qed.
Theorem n_find_enable st v : nStoreFind(nEnableScratch st)v=nTableFind(nPers st)v.
Proof. exact(n_find_reset st true v). Qed.
Theorem n_find_drop st v : nStoreFind(nDropScratch st)v=nTableFind(nPers st)v.
Proof. exact(n_find_reset st false v). Qed.

End AguaLArenaTypedNameOperations.
Print Assumptions AguaLArenaTypedNameOperations.n_string_key_eq_law.
Print Assumptions AguaLArenaTypedNameOperations.n_number_key_eq_law.
Print Assumptions AguaLArenaTypedNameOperations.n_der_of_view_congr.
Print Assumptions AguaLArenaTypedNameOperations.n_find_reset.
