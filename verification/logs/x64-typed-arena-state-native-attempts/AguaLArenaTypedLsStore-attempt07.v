(** The concrete level-list store and its computed derived records, following
    ConRon/Arena/Store.lean and the list-capacity guard of Arena/Monad.lean.
    The existing LsTables representation erases the singleton record wrappers
    around ListNode and its table, while retaining every table field.

    mixHash is an explicit parameter: upstream Lean declares that primitive
    opaque. No realization of the primitive or equality with the physical FNV
    fingerprint is asserted here. The computed record contains its full hash
    and parameter flag; only the latter enters the physical list projection.
    The nested LStore is concrete and is preserved by list interning. This is
    not the full EStore/AState update, nor a claim about its other fields. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith.
From ConLeche Require Import X64Words AguaLArenaHandle AguaLArenaTable
 AguaLArenaColumns AguaLArenaUniverseListKeys AguaLArenaUniverseListTables
 AguaLArenaUniverseListTypedIntern AguaLArenaUniverseListCheckedModel
 AguaLArenaTypedNameLevelStore.
Import ListNotations X64Words AguaLArenaHandle AguaLArenaTable
 AguaLArenaColumns AguaLArenaUniverseListKeys AguaLArenaUniverseListTables
 AguaLArenaUniverseListTypedIntern AguaLArenaUniverseListCheckedModel
 AguaLArenaTypedNameLevelStore.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaTypedLsStore.

Record LsStore := MakeLsStore {
 lsLevels:LStore; lsPers:LsTables; lsScr:LsTables; lsScratchOn:bool
}.
Definition lsTablesEmpty : LsTables := empty LsNodeView (handle LevelsKind) LDer.
Definition lsStoreEmpty : LsStore := MakeLsStore lStoreEmpty lsTablesEmpty lsTablesEmpty false.

Definition lsTableGet (tb:LsTables) (h:handle LevelsKind) : option LsNodeView :=
 if tag h=?0 then nth_error(nodes tb)(Z.to_nat(index h)) else None.
Definition lsTableDerAt (tb:LsTables) (h:handle LevelsKind) : LDer :=
 if tag h=?0 then derivedAt LsNodeView (handle LevelsKind) LDer defaultLDer tb (Z.to_nat(index h))
 else defaultLDer.
Definition lsTableGetLen (tb:LsTables) (h:handle LevelsKind) : option nat :=
 if tag h=?0 then option_map (@List.length (handle LevelKind)) (nth_error(nodes tb)(Z.to_nat(index h)))
 else None.

Definition lsStoreView (st:LsStore) (h:handle LevelsKind) : option LsNodeView :=
 if persistent h then lsTableGet(lsPers st)h
 else if lsScratchOn st then lsTableGet(lsScr st)h else None.
Definition lsStoreDerived (st:LsStore) (h:handle LevelsKind) : LDer :=
 if persistent h then lsTableDerAt(lsPers st)h
 else if lsScratchOn st then lsTableDerAt(lsScr st)h else defaultLDer.
Definition lsStoreViewLen (st:LsStore) (h:handle LevelsKind) : option nat :=
 if persistent h then lsTableGetLen(lsPers st)h
 else if lsScratchOn st then lsTableGetLen(lsScr st)h else None.

Fixpoint lsDerOfView (mixHash:word->word->word) (st:LsStore) (key:LsNodeView) : LDer :=
 match key with
 | []=>LevelDerived(W 13)false
 | u::us=>
   let hu:=lStoreDerived(lsLevels st)u in
   let hr:=lsDerOfView mixHash st us in
   LevelDerived(mixHash(levelHash hu)(levelHash hr))
    (levelHasParameter hu || levelHasParameter hr)
 end.

Fixpoint lsLevelsHaveParam (levels:LStore) (key:LsNodeView) : bool :=
 match key with
 | []=>false
 | u::us=>levelHasParameter(lStoreDerived levels u) || lsLevelsHaveParam levels us
 end.

Definition lsStoreFind (st:LsStore) (key:LsNodeView) : option(handle LevelsKind) :=
 match find levelListEq (lsPers st) key with
 | Some h=>Some h
 | None=>if lsScratchOn st then find levelListEq (lsScr st) key else None
 end.

Definition withLsTables (st:LsStore) (p s:LsTables) : LsStore :=
 MakeLsStore(lsLevels st)p s(lsScratchOn st).

(** Store.intern itself is unguarded, as upstream. freshListHandle uses the
    same modular 32-bit narrow-handle arithmetic as Idx.mk; the checked entry
    point below tests capacity only after all enabled probes miss. *)
Definition lsStoreIntern (mixHash:word->word->word) (st:LsStore) (key:LsNodeView)
 : LsStore * handle LevelsKind :=
 match find levelListEq (lsPers st) key with
 | Some h=>(st,h)
 | None=>if lsScratchOn st then
     match find levelListEq (lsScr st) key with
     | Some h=>(st,h)
     | None=>let d:=lsDerOfView mixHash st key in
       let h:=freshListHandle 1 (List.length(nodes(lsScr st))) in
       (withLsTables st (lsPers st)(push levelListEq (lsScr st)key d h),h)
     end
   else let d:=lsDerOfView mixHash st key in
     let h:=freshListHandle 0 (List.length(nodes(lsPers st))) in
     (withLsTables st (push levelListEq (lsPers st)key d h)(lsScr st),h)
 end.

(** None represents the unique capacity-error branch of internLsNode. The
    enclosing EStore/AState update and the CheckError constructor are outside
    this operation's type. Hits are returned even when the selected tier is
    full. No well-formedness or pre-existing room premise is added. *)
Definition lsStoreInternChecked (mixHash:word->word->word) (st:LsStore) (key:LsNodeView)
 : option(handle LevelsKind * LsStore) :=
 match lsStoreFind st key with
 | Some h=>Some(h,st)
 | None=>let selected:=if lsScratchOn st then lsScr st else lsPers st in
   if Z.of_nat(List.length(nodes selected))<?67108864 then
     let '(st',h):=lsStoreIntern mixHash st key in Some(h,st')
   else None
 end.

Definition restoreLsInternResult (st:LsStore) (result:handle LevelsKind * LsTables * LsTables)
 : handle LevelsKind * LsStore :=
 let '(h,p,s):=result in (h,withLsTables st p s).
Definition projectLsStoreInternResult (result:handle LevelsKind * LsStore) :=
 let '(h,st):=result in (h,lsTableWords(lsPers st),lsTableWords(lsScr st)).

Definition lsEnableScratch (st:LsStore) : LsStore :=
 MakeLsStore(lEnableScratch(lsLevels st))(lsPers st)lsTablesEmpty true.
Definition lsDropScratch (st:LsStore) : LsStore :=
 MakeLsStore(lDropScratch(lsLevels st))(lsPers st)lsTablesEmpty false.

Theorem ls_table_get_len tb h:
 lsTableGetLen tb h=option_map (@List.length (handle LevelKind))(lsTableGet tb h).
Proof. unfold lsTableGetLen,lsTableGet;destruct(tag h=?0);reflexivity. Qed.

Theorem ls_table_derived_row tb h d:
 tag h=0 -> nth_error(derived tb)(Z.to_nat(index h))=Some d -> lsTableDerAt tb h=d.
Proof.
 intros Tag Row;unfold lsTableDerAt;rewrite Tag.
 change(nth (Z.to_nat(index h))(derived tb)defaultLDer=d).
 apply nth_error_nth;exact Row.
Qed.

Theorem ls_table_derived_outside tb h:
 (List.length(derived tb)<=Z.to_nat(index h))%nat -> lsTableDerAt tb h=defaultLDer.
Proof.
 intro Outside;unfold lsTableDerAt;destruct(tag h=?0);[|reflexivity].
 unfold derivedAt;apply nth_overflow;exact Outside.
Qed.

Theorem ls_table_push_preserves_view tb key d fresh observed value:
 lsTableGet tb observed=Some value ->
 lsTableGet(push levelListEq tb key d fresh)observed=Some value.
Proof.
 unfold lsTableGet;destruct(tag observed=?0);[|intro Old;exact Old].
 intro Old;cbn [push nodes].
 rewrite nth_error_app1;[exact Old|apply nth_error_Some;rewrite Old;discriminate].
Qed.

Theorem ls_store_persistent st h:
 persistent h=true ->
 lsStoreView st h=lsTableGet(lsPers st)h /\ lsStoreDerived st h=lsTableDerAt(lsPers st)h.
Proof. intro Tier;unfold lsStoreView,lsStoreDerived;rewrite Tier;split;reflexivity. Qed.

Theorem ls_store_scratch_open st h:
 persistent h=false -> lsScratchOn st=true ->
 lsStoreView st h=lsTableGet(lsScr st)h /\ lsStoreDerived st h=lsTableDerAt(lsScr st)h.
Proof. intros Tier On;unfold lsStoreView,lsStoreDerived;rewrite Tier,On;split;reflexivity. Qed.

Theorem ls_store_scratch_closed st h:
 persistent h=false -> lsScratchOn st=false ->
 lsStoreView st h=None /\ lsStoreDerived st h=defaultLDer.
Proof. intros Tier Off;unfold lsStoreView,lsStoreDerived;rewrite Tier,Off;split;reflexivity. Qed.

Theorem ls_store_view_len st h:
 lsStoreViewLen st h=option_map (@List.length (handle LevelKind))(lsStoreView st h).
Proof.
 unfold lsStoreViewLen,lsStoreView;destruct(persistent h);[apply ls_table_get_len|].
 destruct(lsScratchOn st);[apply ls_table_get_len|reflexivity].
Qed.

Theorem ls_der_of_view_nil mixHash st:
 lsDerOfView mixHash st []=LevelDerived(W 13)false.
Proof. reflexivity. Qed.

Theorem ls_der_of_view_cons mixHash st u us:
 lsDerOfView mixHash st (u::us)=
 LevelDerived(mixHash(levelHash(lStoreDerived(lsLevels st)u))(levelHash(lsDerOfView mixHash st us)))
  (levelHasParameter(lStoreDerived(lsLevels st)u) || levelHasParameter(lsDerOfView mixHash st us)).
Proof. reflexivity. Qed.

Theorem ls_der_of_view_has_param mixHash st key:
 levelHasParameter(lsDerOfView mixHash st key)=lsLevelsHaveParam(lsLevels st)key.
Proof.
 induction key as [|u us IH];[reflexivity|].
 cbn [lsDerOfView lsLevelsHaveParam levelHasParameter];rewrite IH;reflexivity.
Qed.

Theorem ls_der_of_view_has_param_independent mixHash mixHash' st key:
 levelHasParameter(lsDerOfView mixHash st key)=levelHasParameter(lsDerOfView mixHash' st key).
Proof. rewrite !ls_der_of_view_has_param;reflexivity. Qed.

Theorem ls_der_of_view_only_levels mixHash st st' key:
 lsLevels st=lsLevels st' -> lsDerOfView mixHash st key=lsDerOfView mixHash st' key.
Proof.
 intro Levels;induction key as [|u us IH];[reflexivity|].
 rewrite !ls_der_of_view_cons,Levels,IH;reflexivity.
Qed.

Theorem ls_der_of_view_singleton mixHash st u:
 lsDerOfView mixHash st [u]=
 LevelDerived(mixHash(levelHash(lStoreDerived(lsLevels st)u))(W 13))
  (levelHasParameter(lStoreDerived(lsLevels st)u)).
Proof. cbn [lsDerOfView levelHash levelHasParameter];rewrite Bool.orb_false_r;reflexivity. Qed.

Theorem ls_store_find_persistent st key h:
 find levelListEq (lsPers st) key=Some h -> lsStoreFind st key=Some h.
Proof. intro Hit;unfold lsStoreFind;rewrite Hit;reflexivity. Qed.

Theorem ls_store_find_scratch_closed st key:
 find levelListEq (lsPers st) key=None -> lsScratchOn st=false -> lsStoreFind st key=None.
Proof. intros Miss Off;unfold lsStoreFind;rewrite Miss,Off;reflexivity. Qed.

Theorem ls_store_persistent_push_preserves_view st key d fresh observed value:
 lsStoreView st observed=Some value ->
 lsStoreView(withLsTables st (push levelListEq (lsPers st)key d fresh)(lsScr st))observed=Some value.
Proof.
 unfold lsStoreView;cbn [withLsTables lsLevels lsPers lsScr lsScratchOn].
 destruct(persistent observed);[apply ls_table_push_preserves_view|intro Old;exact Old].
Qed.

Theorem ls_store_scratch_push_preserves_view st key d fresh observed value:
 lsStoreView st observed=Some value ->
 lsStoreView(withLsTables st (lsPers st)(push levelListEq (lsScr st)key d fresh))observed=Some value.
Proof.
 unfold lsStoreView;cbn [withLsTables lsLevels lsPers lsScr lsScratchOn].
 destruct(persistent observed);[intro Old;exact Old|].
 destruct(lsScratchOn st);[apply ls_table_push_preserves_view|intro Old;exact Old].
Qed.

Theorem ls_store_intern_preserves_view mixHash st key observed value:
 lsStoreView st observed=Some value ->
 lsStoreView(fst(lsStoreIntern mixHash st key))observed=Some value.
Proof.
 intro Old;unfold lsStoreIntern.
 destruct(find levelListEq (lsPers st)key);[exact Old|].
 destruct(lsScratchOn st).
 - destruct(find levelListEq (lsScr st)key);[exact Old|].
   cbn [fst];apply ls_store_scratch_push_preserves_view;exact Old.
 - cbn [fst];apply ls_store_persistent_push_preserves_view;exact Old.
Qed.

Theorem ls_store_intern_checked_tables mixHash st key:
 lsStoreInternChecked mixHash st key=
 option_map(restoreLsInternResult st)
  (typedListInternChecked key (lsDerOfView mixHash st key)(lsScratchOn st)(lsPers st)(lsScr st)).
Proof.
 destruct st as [levels p s on].
 unfold lsStoreInternChecked,lsStoreFind,lsStoreIntern,typedListInternChecked.
 cbn [lsPers lsScr lsScratchOn].
 destruct(find levelListEq p key)as[h|]eqn:Pers;[reflexivity|].
 destruct on.
 - destruct(find levelListEq s key)as[h|]eqn:Scr;[reflexivity|].
   destruct(Z.of_nat(List.length(nodes s))<?67108864);reflexivity.
 - destruct(Z.of_nat(List.length(nodes p))<?67108864);reflexivity.
Qed.

Theorem ls_store_intern_checked_persistent_hit mixHash st key h:
 find levelListEq (lsPers st) key=Some h ->
 lsStoreInternChecked mixHash st key=Some(h,st).
Proof. intro Hit;unfold lsStoreInternChecked;rewrite(ls_store_find_persistent st key h Hit);reflexivity. Qed.

Theorem ls_store_intern_checked_scratch_hit mixHash st key h:
 find levelListEq (lsPers st) key=None -> lsScratchOn st=true ->
 find levelListEq (lsScr st) key=Some h ->
 lsStoreInternChecked mixHash st key=Some(h,st).
Proof. intros Miss On Hit;unfold lsStoreInternChecked,lsStoreFind;rewrite Miss,On,Hit;reflexivity. Qed.

Theorem ls_store_intern_checked_exhausted mixHash st key:
 lsStoreFind st key=None ->
 (Z.of_nat(List.length(nodes(if lsScratchOn st then lsScr st else lsPers st)))<?67108864)=false ->
 lsStoreInternChecked mixHash st key=None.
Proof.
 intros Miss Full;unfold lsStoreInternChecked;rewrite Miss;cbn beta iota zeta.
 destruct(lsScratchOn st);cbn beta iota zeta in Full |- *;rewrite Full;reflexivity.
Qed.

Theorem ls_store_intern_checked_preserves_levels mixHash st key h st':
 lsStoreInternChecked mixHash st key=Some(h,st') ->
 lsLevels st'=lsLevels st /\ lsScratchOn st'=lsScratchOn st.
Proof.
 rewrite ls_store_intern_checked_tables.
 destruct(typedListInternChecked key (lsDerOfView mixHash st key)(lsScratchOn st)(lsPers st)(lsScr st))
  as[[[h' p]s]|];[|discriminate].
 cbn [option_map restoreLsInternResult];intro Result;inversion Result;subst.
 split;reflexivity.
Qed.

(** This is the existing-level-list part of upstream LsStep. It needs no
    shape, tier, capacity or well-formedness premise on the observed handle:
    a successful old lookup already selects an existing row, and appending
    to either table preserves that row. *)
Theorem ls_store_intern_checked_preserves_view mixHash st key h st' observed value:
 lsStoreInternChecked mixHash st key=Some(h,st') ->
 lsStoreView st observed=Some value -> lsStoreView st' observed=Some value.
Proof.
 intros Result Old;unfold lsStoreInternChecked in Result.
 destruct(lsStoreFind st key);[inversion Result;subst;exact Old|].
 cbn beta iota zeta in Result;unfold LsTables in Result.
 destruct(Z.of_nat(List.length(nodes(if lsScratchOn st then lsScr st else lsPers st)))<?67108864);
  [|discriminate].
 destruct(lsStoreIntern mixHash st key)as[updated returned]eqn:Intern.
 inversion Result;subst.
 pose proof(ls_store_intern_preserves_view mixHash st key observed value Old)as Preserved.
 rewrite Intern in Preserved;exact Preserved.
Qed.

Theorem ls_store_intern_checked_physical mixHash st key:
 universeListInternChecked(lsWords key)(hpWord(lsDerOfView mixHash st key))
  (lsScratchOn st)(lsTableWords(lsPers st))(lsTableWords(lsScr st))=
 option_map projectLsStoreInternResult(lsStoreInternChecked mixHash st key).
Proof.
 rewrite typed_list_intern_checked_representation,ls_store_intern_checked_tables.
 destruct(typedListInternChecked key (lsDerOfView mixHash st key)(lsScratchOn st)(lsPers st)(lsScr st))
  as[[[h p]s]|];reflexivity.
Qed.

Theorem ls_enable_scratch_shape st:
 lsPers(lsEnableScratch st)=lsPers st /\
 lsScr(lsEnableScratch st)=lsTablesEmpty /\ lsScratchOn(lsEnableScratch st)=true /\
 lsLevels(lsEnableScratch st)=lEnableScratch(lsLevels st).
Proof. repeat split;reflexivity. Qed.

Theorem ls_drop_scratch_shape st:
 lsPers(lsDropScratch st)=lsPers st /\
 lsScr(lsDropScratch st)=lsTablesEmpty /\ lsScratchOn(lsDropScratch st)=false /\
 lsLevels(lsDropScratch st)=lDropScratch(lsLevels st).
Proof. repeat split;reflexivity. Qed.

End AguaLArenaTypedLsStore.
Print Assumptions AguaLArenaTypedLsStore.ls_table_derived_row.
Print Assumptions AguaLArenaTypedLsStore.ls_table_derived_outside.
Print Assumptions AguaLArenaTypedLsStore.ls_table_push_preserves_view.
Print Assumptions AguaLArenaTypedLsStore.ls_der_of_view_has_param.
Print Assumptions AguaLArenaTypedLsStore.ls_der_of_view_has_param_independent.
Print Assumptions AguaLArenaTypedLsStore.ls_der_of_view_only_levels.
Print Assumptions AguaLArenaTypedLsStore.ls_store_intern_checked_tables.
Print Assumptions AguaLArenaTypedLsStore.ls_store_intern_checked_persistent_hit.
Print Assumptions AguaLArenaTypedLsStore.ls_store_intern_checked_scratch_hit.
Print Assumptions AguaLArenaTypedLsStore.ls_store_intern_checked_exhausted.
Print Assumptions AguaLArenaTypedLsStore.ls_store_intern_checked_preserves_levels.
Print Assumptions AguaLArenaTypedLsStore.ls_store_intern_preserves_view.
Print Assumptions AguaLArenaTypedLsStore.ls_store_intern_checked_preserves_view.
Print Assumptions AguaLArenaTypedLsStore.ls_store_intern_checked_physical.
