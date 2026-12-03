(** Concrete typed name and level stores from ConRon/Arena/Store.lean.
    The node-record wrappers are represented by unit, products and handles.
    String components use Syntax.Name's established list-nat representation;
    relating that representation to Lean String remains an encoding boundary.
    Numeric name components remain unbounded nat, not machine words.

    Every upstream table retains its nodes, full derived column and cons map.
    Nested scratch flags are independent data. In particular these definitions
    neither assume well-formedness nor repair inconsistent derived columns.
    LTables.get rejects wide parameter handles, whereas LTables.derAt reads
    the parameter column for the same handle, exactly as upstream does. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith.
From ConLeche Require Import X64Words AguaLArenaHandle AguaLArenaTable
 AguaLArenaColumns AguaLArenaUniverseListTables.
Import ListNotations X64Words AguaLArenaHandle AguaLArenaTable
 AguaLArenaColumns AguaLArenaUniverseListTables.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaTypedNameLevelStore.

Inductive NNodeView :=
| NAnonymous
| NString (parent:handle NameKind) (component:list nat)
| NNumber (parent:handle NameKind) (number:nat).

Record NTables := MakeNTables {
 nAnons:table unit (handle NameKind) word;
 nStrs:table (handle NameKind * list nat) (handle NameKind) word;
 nNums:table (handle NameKind * nat) (handle NameKind) word
}.
Record NStore := MakeNStore {
 nPers:NTables; nScr:NTables; nScratchOn:bool
}.

Definition nTablesEmpty : NTables := MakeNTables
 (empty unit (handle NameKind) word)
 (empty (handle NameKind * list nat) (handle NameKind) word)
 (empty (handle NameKind * nat) (handle NameKind) word).
Definition nStoreEmpty : NStore := MakeNStore nTablesEmpty nTablesEmpty false.

Definition nTableGet (tb:NTables) (h:handle NameKind) : option NNodeView :=
 let i:=Z.to_nat(index h) in
 if tag h=?0 then option_map (fun _=>NAnonymous) (nth_error(nodes(nAnons tb))i)
 else if tag h=?1 then option_map (fun r=>NString(fst r)(snd r)) (nth_error(nodes(nStrs tb))i)
 else if tag h=?2 then option_map (fun r=>NNumber(fst r)(snd r)) (nth_error(nodes(nNums tb))i)
 else None.

Definition nTableDerAt (tb:NTables) (h:handle NameKind) : word :=
 let i:=Z.to_nat(index h) in
 if tag h=?0 then derivedAt unit (handle NameKind) word (W 0) (nAnons tb) i
 else if tag h=?1 then derivedAt (handle NameKind * list nat) (handle NameKind) word (W 0) (nStrs tb) i
 else if tag h=?2 then derivedAt (handle NameKind * nat) (handle NameKind) word (W 0) (nNums tb) i
 else W 0.

Definition nStoreView (st:NStore) (h:handle NameKind) : option NNodeView :=
 if persistent h then nTableGet(nPers st)h
 else if nScratchOn st then nTableGet(nScr st)h else None.
Definition nStoreDerived (st:NStore) (h:handle NameKind) : word :=
 if persistent h then nTableDerAt(nPers st)h
 else if nScratchOn st then nTableDerAt(nScr st)h else W 0.

Definition nEnableScratch (st:NStore) : NStore := MakeNStore(nPers st)nTablesEmpty true.
Definition nDropScratch (st:NStore) : NStore := MakeNStore(nPers st)nTablesEmpty false.

Inductive LNodeView :=
| LZeroView
| LSuccView (u:handle LevelKind)
| LMaxView (u v:handle LevelKind)
| LIMaxView (u v:handle LevelKind)
| LParamView (n:handle NameKind).

Record LTables := MakeLTables {
 lZeros:table unit (handle LevelKind) LDer;
 lSuccs:table (handle LevelKind) (handle LevelKind) LDer;
 lMaxs:table (handle LevelKind * handle LevelKind) (handle LevelKind) LDer;
 lIMaxs:table (handle LevelKind * handle LevelKind) (handle LevelKind) LDer;
 lParams:table (handle NameKind) (handle LevelKind) LDer
}.
Record LStore := MakeLStore {
 lNames:NStore; lPers:LTables; lScr:LTables; lScratchOn:bool
}.

Definition lTablesEmpty : LTables := MakeLTables
 (empty unit (handle LevelKind) LDer)
 (empty (handle LevelKind) (handle LevelKind) LDer)
 (empty (handle LevelKind * handle LevelKind) (handle LevelKind) LDer)
 (empty (handle LevelKind * handle LevelKind) (handle LevelKind) LDer)
 (empty (handle NameKind) (handle LevelKind) LDer).
Definition lStoreEmpty : LStore := MakeLStore nStoreEmpty lTablesEmpty lTablesEmpty false.

Definition lTableGet (tb:LTables) (h:handle LevelKind) : option LNodeView :=
 let i:=Z.to_nat(index h) in
 if tag h=?0 then option_map (fun _=>LZeroView) (nth_error(nodes(lZeros tb))i)
 else if tag h=?1 then option_map LSuccView (nth_error(nodes(lSuccs tb))i)
 else if tag h=?2 then option_map (fun r=>LMaxView(fst r)(snd r)) (nth_error(nodes(lMaxs tb))i)
 else if tag h=?3 then option_map (fun r=>LIMaxView(fst r)(snd r)) (nth_error(nodes(lIMaxs tb))i)
 else if tag h=?4 then
   if isWide h then None else option_map LParamView (nth_error(nodes(lParams tb))i)
 else None.

Definition lTableDerAt (tb:LTables) (h:handle LevelKind) : LDer :=
 let i:=Z.to_nat(index h) in
 if tag h=?0 then derivedAt unit (handle LevelKind) LDer defaultLDer (lZeros tb) i
 else if tag h=?1 then derivedAt (handle LevelKind) (handle LevelKind) LDer defaultLDer (lSuccs tb) i
 else if tag h=?2 then derivedAt (handle LevelKind * handle LevelKind) (handle LevelKind) LDer defaultLDer (lMaxs tb) i
 else if tag h=?3 then derivedAt (handle LevelKind * handle LevelKind) (handle LevelKind) LDer defaultLDer (lIMaxs tb) i
 else if tag h=?4 then derivedAt (handle NameKind) (handle LevelKind) LDer defaultLDer (lParams tb) i
 else defaultLDer.

Definition lStoreView (st:LStore) (h:handle LevelKind) : option LNodeView :=
 if persistent h then lTableGet(lPers st)h
 else if lScratchOn st then lTableGet(lScr st)h else None.
Definition lStoreDerived (st:LStore) (h:handle LevelKind) : LDer :=
 if persistent h then lTableDerAt(lPers st)h
 else if lScratchOn st then lTableDerAt(lScr st)h else defaultLDer.

Definition lEnableScratch (st:LStore) : LStore :=
 MakeLStore(nEnableScratch(lNames st))(lPers st)lTablesEmpty true.
Definition lDropScratch (st:LStore) : LStore :=
 MakeLStore(nDropScratch(lNames st))(lPers st)lTablesEmpty false.

Theorem n_table_number_get tb h parent number:
 tag h=2 -> nth_error(nodes(nNums tb))(Z.to_nat(index h))=Some(parent,number) ->
 nTableGet tb h=Some(NNumber parent number).
Proof.
 intros Tag Row;unfold nTableGet;rewrite Tag.
 change(option_map(fun r=>NNumber(fst r)(snd r))
  (nth_error(nodes(nNums tb))(Z.to_nat(index h)))=Some(NNumber parent number)).
 rewrite Row;reflexivity.
Qed.

Theorem n_store_persistent st h:
 persistent h=true ->
 nStoreView st h=nTableGet(nPers st)h /\ nStoreDerived st h=nTableDerAt(nPers st)h.
Proof. intro Tier;unfold nStoreView,nStoreDerived;rewrite Tier;split;reflexivity. Qed.

Theorem n_store_scratch_open st h:
 persistent h=false -> nScratchOn st=true ->
 nStoreView st h=nTableGet(nScr st)h /\ nStoreDerived st h=nTableDerAt(nScr st)h.
Proof. intros Tier On;unfold nStoreView,nStoreDerived;rewrite Tier,On;split;reflexivity. Qed.

Theorem n_store_scratch_closed st h:
 persistent h=false -> nScratchOn st=false ->
 nStoreView st h=None /\ nStoreDerived st h=W 0.
Proof. intros Tier Off;unfold nStoreView,nStoreDerived;rewrite Tier,Off;split;reflexivity. Qed.

Theorem l_table_zero_derived tb h:
 tag h=0 -> lTableDerAt tb h=
 derivedAt unit (handle LevelKind) LDer defaultLDer (lZeros tb)(Z.to_nat(index h)).
Proof. intro Tag;unfold lTableDerAt;rewrite Tag;reflexivity. Qed.

Theorem l_table_parameter_derived tb h:
 tag h=4 -> lTableDerAt tb h=
 derivedAt (handle NameKind) (handle LevelKind) LDer defaultLDer (lParams tb)(Z.to_nat(index h)).
Proof. intro Tag;unfold lTableDerAt;rewrite Tag;reflexivity. Qed.

Theorem l_table_parameter_get tb h name:
 tag h=4 -> isWide h=false ->
 nth_error(nodes(lParams tb))(Z.to_nat(index h))=Some name ->
 lTableGet tb h=Some(LParamView name).
Proof.
 intros Tag Narrow Row;unfold lTableGet;rewrite Tag.
 change((if isWide h then None else option_map LParamView
  (nth_error(nodes(lParams tb))(Z.to_nat(index h))))=Some(LParamView name)).
 rewrite Narrow,Row;reflexivity.
Qed.

Theorem l_table_wide_parameter_asymmetry tb h:
 isWide h=true ->
 lTableGet tb h=None /\ lTableDerAt tb h=
 derivedAt (handle NameKind) (handle LevelKind) LDer defaultLDer (lParams tb)(Z.to_nat(index h)).
Proof.
 intro Wide;assert(Tag:tag h=4)by(unfold tag;rewrite Wide;reflexivity).
 split.
 - unfold lTableGet;rewrite Tag.
   change((if isWide h then None else option_map LParamView
    (nth_error(nodes(lParams tb))(Z.to_nat(index h))))=None).
   rewrite Wide;reflexivity.
 - apply l_table_parameter_derived;exact Tag.
Qed.

Theorem l_table_parameter_outside tb h:
 tag h=4 ->
 (List.length(derived(lParams tb))<=Z.to_nat(index h))%nat ->
 lTableDerAt tb h=defaultLDer.
Proof.
 intros Tag Outside;rewrite(l_table_parameter_derived tb h Tag).
 unfold derivedAt;apply nth_overflow;exact Outside.
Qed.

Theorem l_table_parameter_derived_row tb h d:
 tag h=4 -> nth_error(derived(lParams tb))(Z.to_nat(index h))=Some d ->
 lTableDerAt tb h=d.
Proof.
 intros Tag Row;rewrite(l_table_parameter_derived tb h Tag).
 unfold derivedAt;apply nth_error_nth;exact Row.
Qed.

Theorem l_store_persistent st h:
 persistent h=true ->
 lStoreView st h=lTableGet(lPers st)h /\ lStoreDerived st h=lTableDerAt(lPers st)h.
Proof. intro Tier;unfold lStoreView,lStoreDerived;rewrite Tier;split;reflexivity. Qed.

Theorem l_store_scratch_open st h:
 persistent h=false -> lScratchOn st=true ->
 lStoreView st h=lTableGet(lScr st)h /\ lStoreDerived st h=lTableDerAt(lScr st)h.
Proof. intros Tier On;unfold lStoreView,lStoreDerived;rewrite Tier,On;split;reflexivity. Qed.

Theorem l_store_scratch_closed st h:
 persistent h=false -> lScratchOn st=false ->
 lStoreView st h=None /\ lStoreDerived st h=defaultLDer.
Proof. intros Tier Off;unfold lStoreView,lStoreDerived;rewrite Tier,Off;split;reflexivity. Qed.

Theorem l_store_derived_ignores_name_store ns ns' p s on h:
 lStoreDerived(MakeLStore ns p s on)h=lStoreDerived(MakeLStore ns' p s on)h.
Proof. reflexivity. Qed.

Theorem l_enable_scratch_shape st:
 lPers(lEnableScratch st)=lPers st /\
 lScr(lEnableScratch st)=lTablesEmpty /\ lScratchOn(lEnableScratch st)=true /\
 lNames(lEnableScratch st)=nEnableScratch(lNames st).
Proof. repeat split;reflexivity. Qed.

Theorem l_drop_scratch_shape st:
 lPers(lDropScratch st)=lPers st /\
 lScr(lDropScratch st)=lTablesEmpty /\ lScratchOn(lDropScratch st)=false /\
 lNames(lDropScratch st)=nDropScratch(lNames st).
Proof. repeat split;reflexivity. Qed.

End AguaLArenaTypedNameLevelStore.
Print Assumptions AguaLArenaTypedNameLevelStore.n_table_number_get.
Print Assumptions AguaLArenaTypedNameLevelStore.l_table_wide_parameter_asymmetry.
Print Assumptions AguaLArenaTypedNameLevelStore.l_table_parameter_outside.
Print Assumptions AguaLArenaTypedNameLevelStore.l_table_parameter_derived_row.
Print Assumptions AguaLArenaTypedNameLevelStore.l_store_scratch_closed.
Print Assumptions AguaLArenaTypedNameLevelStore.l_store_derived_ignores_name_store.
