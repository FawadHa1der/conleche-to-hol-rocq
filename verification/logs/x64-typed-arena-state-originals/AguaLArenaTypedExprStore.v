(** Concrete expression-store values from pinned ConRon/Arena/Store.lean.
    The ten constructor tables retain their node, derived and cons columns.
    Single-field wrappers are erased; multi-field records use explicit ordered
    products. Nat fields remain unbounded, and literals use Syntax.Literal.
    These definitions port the store and its reads/list update, not yet every
    expression constructor's interning operation or its semantic invariant. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith.
From ConLeche Require Import Syntax X64Words AguaLArenaHandle AguaLArenaTable
 AguaLArenaColumns AguaLArenaUniverseListKeys AguaLArenaTypedLsStore.
Import ListNotations X64Words AguaLArenaHandle AguaLArenaTable
 AguaLArenaColumns AguaLArenaUniverseListKeys AguaLArenaTypedLsStore.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaTypedExprStore.

Inductive ENodeView :=
| EBVarView (i:nat)
| EFVarView (i:nat) (ty:handle ExprKind)
| ESortView (u:handle LevelKind)
| EConstView (n:handle NameKind) (us:handle LevelsKind)
| EAppView (f a:handle ExprKind)
| ELamView (ty body:handle ExprKind)
| EForallView (ty body:handle ExprKind)
| ELetView (ty val body:handle ExprKind)
| ELitView (l:Syntax.Literal)
| EProjView (n:handle NameKind) (i:nat) (e:handle ExprKind).

Record ETables := MakeETables {
 eBVars:table nat (handle ExprKind) word;
 eFVars:table (nat * handle ExprKind) (handle ExprKind) word;
 eSorts:table (handle LevelKind) (handle ExprKind) word;
 eConsts:table (handle NameKind * handle LevelsKind) (handle ExprKind) word;
 eApps:table (handle ExprKind * handle ExprKind) (handle ExprKind) word;
 eLams:table (handle ExprKind * handle ExprKind) (handle ExprKind) word;
 eForalls:table (handle ExprKind * handle ExprKind) (handle ExprKind) word;
 eLets:table (handle ExprKind * (handle ExprKind * handle ExprKind)) (handle ExprKind) word;
 eLits:table Syntax.Literal (handle ExprKind) word;
 eProjs:table (handle NameKind * (nat * handle ExprKind)) (handle ExprKind) word
}.
Record EStore := MakeEStore {
 eLists:LsStore; ePers:ETables; eScr:ETables; eScratchOn:bool
}.

Definition eTablesEmpty : ETables := MakeETables
 (empty nat (handle ExprKind) word)
 (empty (nat * handle ExprKind) (handle ExprKind) word)
 (empty (handle LevelKind) (handle ExprKind) word)
 (empty (handle NameKind * handle LevelsKind) (handle ExprKind) word)
 (empty (handle ExprKind * handle ExprKind) (handle ExprKind) word)
 (empty (handle ExprKind * handle ExprKind) (handle ExprKind) word)
 (empty (handle ExprKind * handle ExprKind) (handle ExprKind) word)
 (empty (handle ExprKind * (handle ExprKind * handle ExprKind)) (handle ExprKind) word)
 (empty Syntax.Literal (handle ExprKind) word)
 (empty (handle NameKind * (nat * handle ExprKind)) (handle ExprKind) word).
Definition eStoreEmpty := MakeEStore lsStoreEmpty eTablesEmpty eTablesEmpty false.

Definition eTableCount (t:ETables) : nat :=
 (List.length(nodes(eBVars t))+List.length(nodes(eFVars t))+
  List.length(nodes(eSorts t))+List.length(nodes(eConsts t))+
  List.length(nodes(eApps t))+List.length(nodes(eLams t))+
  List.length(nodes(eForalls t))+List.length(nodes(eLets t))+
  List.length(nodes(eLits t))+List.length(nodes(eProjs t)))%nat.

Definition eTableGet (t:ETables) (h:handle ExprKind) : option ENodeView :=
 let i:=Z.to_nat(index h) in
 if tag h=?0 then option_map EBVarView (nth_error(nodes(eBVars t))i)
 else if tag h=?1 then option_map (fun r=>EFVarView(fst r)(snd r)) (nth_error(nodes(eFVars t))i)
 else if tag h=?2 then option_map ESortView (nth_error(nodes(eSorts t))i)
 else if tag h=?3 then option_map (fun r=>EConstView(fst r)(snd r)) (nth_error(nodes(eConsts t))i)
 else if tag h=?4 then
   if isWide h then option_map (fun r=>EAppView(fst r)(snd r)) (nth_error(nodes(eApps t))i) else None
 else if tag h=?5 then option_map (fun r=>ELamView(fst r)(snd r)) (nth_error(nodes(eLams t))i)
 else if tag h=?6 then option_map (fun r=>EForallView(fst r)(snd r)) (nth_error(nodes(eForalls t))i)
 else if tag h=?7 then option_map (fun r=>ELetView(fst r)(fst(snd r))(snd(snd r))) (nth_error(nodes(eLets t))i)
 else if tag h=?8 then option_map ELitView (nth_error(nodes(eLits t))i)
 else if tag h=?9 then option_map (fun r=>EProjView(fst r)(fst(snd r))(snd(snd r))) (nth_error(nodes(eProjs t))i)
 else None.

(** Like upstream derAt, the app arm reads the column even for a narrow
    tag-4 handle; only get rejects that shape. *)
Definition eTableDerAt (t:ETables) (h:handle ExprKind) : word :=
 let i:=Z.to_nat(index h) in
 if tag h=?0 then derivedAt _ _ _ (W 0) (eBVars t) i
 else if tag h=?1 then derivedAt _ _ _ (W 0) (eFVars t) i
 else if tag h=?2 then derivedAt _ _ _ (W 0) (eSorts t) i
 else if tag h=?3 then derivedAt _ _ _ (W 0) (eConsts t) i
 else if tag h=?4 then derivedAt _ _ _ (W 0) (eApps t) i
 else if tag h=?5 then derivedAt _ _ _ (W 0) (eLams t) i
 else if tag h=?6 then derivedAt _ _ _ (W 0) (eForalls t) i
 else if tag h=?7 then derivedAt _ _ _ (W 0) (eLets t) i
 else if tag h=?8 then derivedAt _ _ _ (W 0) (eLits t) i
 else if tag h=?9 then derivedAt _ _ _ (W 0) (eProjs t) i
 else W 0.

Definition eStoreView (st:EStore) (h:handle ExprKind) : option ENodeView :=
 if persistent h then eTableGet(ePers st)h
 else if eScratchOn st then eTableGet(eScr st)h else None.
Definition eStoreDerived (st:EStore) (h:handle ExprKind) : word :=
 if persistent h then eTableDerAt(ePers st)h
 else if eScratchOn st then eTableDerAt(eScr st)h else W 0.

Definition withELists (st:EStore) (lss:LsStore) : EStore :=
 MakeEStore lss (ePers st)(eScr st)(eScratchOn st).

(** The temporary empty-store assignments in upstream are value-equivalent
    to this record update; every other expression-store field is preserved. *)
Definition eStoreInternLevels (mixHash:word->word->word) (st:EStore) (key:LsNodeView)
 : EStore * handle LevelsKind :=
 let '(lss,h):=lsStoreIntern mixHash (eLists st) key in (withELists st lss,h).

Definition eEnableScratch (st:EStore) : EStore :=
 MakeEStore(lsEnableScratch(eLists st))(ePers st)eTablesEmpty true.
Definition eDropScratch (st:EStore) : EStore :=
 MakeEStore(lsDropScratch(eLists st))(ePers st)eTablesEmpty false.

Theorem e_table_narrow_app_rejected t h:
 tag h=4 -> isWide h=false -> eTableGet t h=None.
Proof. intros Tag Shape;unfold eTableGet;rewrite Tag;cbn;rewrite Shape;reflexivity. Qed.

Theorem e_table_app_derived t h:
 tag h=4 -> eTableDerAt t h=derivedAt _ _ _ (W 0)(eApps t)(Z.to_nat(index h)).
Proof. intro Tag;unfold eTableDerAt;rewrite Tag;reflexivity. Qed.

Theorem e_store_scratch_closed st h:
 persistent h=false -> eScratchOn st=false ->
 eStoreView st h=None /\ eStoreDerived st h=W 0.
Proof. intros Tier Off;unfold eStoreView,eStoreDerived;rewrite Tier,Off;split;reflexivity. Qed.

Theorem with_e_lists_fields st lss:
 eLists(withELists st lss)=lss /\ ePers(withELists st lss)=ePers st /\
 eScr(withELists st lss)=eScr st /\ eScratchOn(withELists st lss)=eScratchOn st.
Proof. repeat split;reflexivity. Qed.

Theorem with_e_lists_reads st lss h:
 eStoreView(withELists st lss)h=eStoreView st h /\
 eStoreDerived(withELists st lss)h=eStoreDerived st h.
Proof. split;reflexivity. Qed.

Theorem intern_levels_result mixHash st key lss h:
 lsStoreIntern mixHash(eLists st)key=(lss,h) ->
 eStoreInternLevels mixHash st key=(withELists st lss,h).
Proof. intro Run;unfold eStoreInternLevels;rewrite Run;reflexivity. Qed.

End AguaLArenaTypedExprStore.
Print Assumptions AguaLArenaTypedExprStore.e_table_narrow_app_rejected.
Print Assumptions AguaLArenaTypedExprStore.e_table_app_derived.
Print Assumptions AguaLArenaTypedExprStore.with_e_lists_reads.
Print Assumptions AguaLArenaTypedExprStore.intern_levels_result.
