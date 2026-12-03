(** The actual miss branch of pinned LStore.intern. Both complete table
    tiers, the scratch flag, and all source child/hash inputs are retained.
    This module proves concrete append equations; it does not assume an
    abstract extension relation or an interner-correctness premise. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaLArenaHandle AguaLArenaHandleFields
 AguaLArenaTable AguaLArenaTypedNameLevelStore AguaLArenaTypedLevelDenotation
 AguaLArenaTypedLevelRank AguaLArenaTypedLevelOperations AguaLArenaTypedLevelInternTables
 AguaLArenaTypedNameOperations AguaLArenaTypedNameRank.
Import ListNotations X64Words AguaLArenaHandle AguaLArenaHandleFields AguaLArenaTable
 AguaLArenaTypedNameLevelStore AguaLArenaTypedLevelDenotation AguaLArenaTypedLevelRank
 AguaLArenaTypedLevelOperations AguaLArenaTypedLevelInternTables
 AguaLArenaTypedNameOperations AguaLArenaTypedNameRank.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaTypedLevelInternAppend.

Definition lSelected (st:LStore) : LTables := if lScratchOn st then lScr st else lPers st.
Definition lStoreFresh (st:LStore) (v:LNodeView) : handle LevelKind :=
 lFreshHandle(lSelected st)v(HW(if lScratchOn st then 1 else 0)).
Definition lStoreAppend (hashes:NameHashPrimitives) (st:LStore) (v:LNodeView) : LStore :=
 let h:=lStoreFresh st v in let d:=lStoreDerOfView hashes st v in
 MakeLStore(lNames st)
  (if lScratchOn st then lPers st else lTablePush(lPers st)v d h)
  (if lScratchOn st then lTablePush(lScr st)v d h else lScr st)
  (lScratchOn st).

Definition LLevelViewOK (st:LStore) (v:LNodeView) : Prop :=
 forall c,In c(lChildren v)->LLive st c.

(** The exact two structural fields of pinned LStore.ViewOK. *)
Record LViewOK (st:LStore) (v:LNodeView) : Prop := MakeLViewOK {
 lvok_levels:LLevelViewOK st v;
 lvok_names:forall n,In n(lNameChildren v)->NLive(lNames st)n
}.

Theorem l_append_names hashes st w : lNames(lStoreAppend hashes st w)=lNames st.
Proof. reflexivity. Qed.

Lemma l_selected_tier st : HU(HW(if lScratchOn st then 1 else 0))=
 if lScratchOn st then 1 else 0.
Proof. destruct(lScratchOn st);rewrite HU_HW;reflexivity. Qed.
Lemma l_selected_tier_bound st : 0<=HU(HW(if lScratchOn st then 1 else 0))<2.
Proof. rewrite l_selected_tier;destruct(lScratchOn st);lia. Qed.
Theorem l_store_fresh_persistent st w : lStoreCapOK st w ->
 persistent(lStoreFresh st w)=negb(lScratchOn st).
Proof.
 intro Cap;destruct(l_fresh_fields(lSelected st)w(HW(if lScratchOn st then 1 else 0))
  (l_selected_tier_bound st)Cap)as[Wide[Tag[Tier Index]]].
 unfold persistent,lStoreFresh;rewrite Tier,l_selected_tier;destruct(lScratchOn st);reflexivity.
Qed.
Theorem l_store_fresh_absent st w : lStoreCapOK st w -> lStoreView st(lStoreFresh st w)=None.
Proof.
 intro Cap;pose proof(l_fresh_at_new(lSelected st)w(HW(if lScratchOn st then 1 else 0))
  (l_selected_tier_bound st)Cap)as At.
 change(lAtNew(lSelected st)w(lStoreFresh st w)=true)in At.
 pose proof(l_at_new_absent(lSelected st)w(lStoreFresh st w)At)as Absent.
 unfold lStoreView;rewrite(l_store_fresh_persistent st w Cap).
 unfold lSelected in Absent;destruct(lScratchOn st);exact Absent.
Qed.
Theorem l_append_flag hashes st w : lScratchOn(lStoreAppend hashes st w)=lScratchOn st.
Proof. reflexivity. Qed.
Theorem l_append_new_view hashes st w : lStoreCapOK st w ->
 lStoreView(lStoreAppend hashes st w)(lStoreFresh st w)=Some w.
Proof.
 intro Cap;pose proof(l_fresh_at_new(lSelected st)w(HW(if lScratchOn st then 1 else 0))
  (l_selected_tier_bound st)Cap)as At.
 change(lAtNew(lSelected st)w(lStoreFresh st w)=true)in At.
 unfold lStoreView;rewrite(l_store_fresh_persistent st w Cap).
 cbn[lStoreAppend lPers lScr lScratchOn].
 unfold lSelected in At;destruct(lScratchOn st);cbn[negb];
 rewrite l_table_get_push,At;reflexivity.
Qed.
Theorem l_append_view_mono hashes st w h v : lStoreView st h=Some v ->
 lStoreView(lStoreAppend hashes st w)h=Some v.
Proof.
 unfold lStoreView;cbn[lStoreAppend lPers lScr lScratchOn].
 destruct(persistent h);destruct(lScratchOn st);intro View;
 try exact View;try discriminate;eapply l_table_push_mono;exact View.
Qed.
Theorem l_append_live_mono hashes st w h : LLive st h -> LLive(lStoreAppend hashes st w)h.
Proof. intros[v View];exists v;eapply l_append_view_mono;exact View. Qed.

Theorem l_append_view_inv hashes st w h v : lStoreCapOK st w ->
 lStoreView(lStoreAppend hashes st w)h=Some v ->
 lStoreView st h=Some v \/ (h=lStoreFresh st w /\ v=w).
Proof.
 intros Cap View.
 assert(NewPers:persistent(lStoreFresh st w)=negb(lScratchOn st))by(apply l_store_fresh_persistent;exact Cap).
 assert(Ext:forall tb,
  tb=lSelected st -> lTableGet(lTablePush tb w(lStoreDerOfView hashes st w)(lStoreFresh st w))h=Some v ->
  persistent h=persistent(lStoreFresh st w) ->
  lTableGet tb h=Some v \/ (h=lStoreFresh st w /\ v=w)).
 { intros tb Selected Get Tier.
   destruct(l_table_push_inv tb w(lStoreDerOfView hashes st w)(lStoreFresh st w)h v Get)as[Old|[At Same]].
   - left;exact Old.
   - right;split;[|exact Same];subst tb;unfold lStoreFresh.
     apply l_at_new_handle.
     + apply l_selected_tier_bound.
     + exact Cap.
     + exact At.
     + exact Tier. }
 unfold lStoreView in View|-*;cbn[lStoreAppend lPers lScr lScratchOn]in View.
 destruct(persistent h)eqn:Pers;destruct(lScratchOn st)eqn:On;try(left;exact View);try discriminate.
 - destruct(Ext(lPers st)ltac:(unfold lSelected;rewrite On;reflexivity)View
    ltac:(rewrite NewPers;rewrite ?On,?Pers;reflexivity))as[Old|New];[left;exact Old|right;exact New].
 - destruct(Ext(lScr st)ltac:(unfold lSelected;rewrite On;reflexivity)View
    ltac:(rewrite NewPers;rewrite ?On,?Pers;reflexivity))as[Old|New];[left;exact Old|right;exact New].
Qed.

Theorem l_append_derived_old hashes st w h :
 LTablesSized(lPers st) -> LTablesSized(lScr st) -> LLive st h ->
 lStoreDerived(lStoreAppend hashes st w)h=lStoreDerived st h.
Proof.
 intros SizedP SizedS[v View];unfold lStoreDerived,lStoreView in *;
 cbn[lStoreAppend lPers lScr lScratchOn].
 destruct(persistent h);destruct(lScratchOn st);try reflexivity;try discriminate;
 eapply l_table_push_derived_old;[exact SizedP|exact View|exact SizedS|exact View].
Qed.
Theorem l_append_derived_new hashes st w :
 LTablesSized(lPers st) -> LTablesSized(lScr st) -> lStoreCapOK st w ->
 lStoreDerived(lStoreAppend hashes st w)(lStoreFresh st w)=lStoreDerOfView hashes st w.
Proof.
 intros SizedP SizedS Cap.
 assert(Sized:LTablesSized(lSelected st))by(unfold lSelected;destruct(lScratchOn st);assumption).
 pose proof(l_table_push_derived_new(lSelected st)w(lStoreDerOfView hashes st w)
  (HW(if lScratchOn st then 1 else 0))Sized(l_selected_tier_bound st)Cap)as Der.
 cbn[lTablesPush fst snd]in Der.
 change(lTableDerAt(lTablePush(lSelected st)w(lStoreDerOfView hashes st w)(lStoreFresh st w))
  (lStoreFresh st w)=lStoreDerOfView hashes st w)in Der.
 unfold lStoreDerived;rewrite(l_store_fresh_persistent st w Cap).
 cbn[lStoreAppend lPers lScr lScratchOn];unfold lSelected in Der;
 destruct(lScratchOn st);exact Der.
Qed.
Theorem l_append_der_of_view hashes st w v :
 LTablesSized(lPers st) -> LTablesSized(lScr st) -> LLevelViewOK st v ->
 lStoreDerOfView hashes(lStoreAppend hashes st w)v=lStoreDerOfView hashes st v.
Proof.
 intros SizedP SizedS Valid;apply l_der_of_view_congr.
 - intros c Child;apply l_append_derived_old;[exact SizedP|exact SizedS|apply Valid;exact Child].
 - intros n Child;reflexivity.
Qed.

Theorem l_append_find_p hashes st w v :
 lTableFind(lPers(lStoreAppend hashes st w))v=
 if lScratchOn st then lTableFind(lPers st)v else
 if lViewEq v w then Some(lStoreFresh st w)else lTableFind(lPers st)v.
Proof. cbn[lStoreAppend lPers];destruct(lScratchOn st);[reflexivity|apply l_table_find_push]. Qed.
Theorem l_append_find_s hashes st w v :
 lTableFind(lScr(lStoreAppend hashes st w))v=
 if lScratchOn st then
  if lViewEq v w then Some(lStoreFresh st w)else lTableFind(lScr st)v
 else lTableFind(lScr st)v.
Proof. cbn[lStoreAppend lScr];destruct(lScratchOn st);[apply l_table_find_push|reflexivity]. Qed.
Theorem l_append_count hashes st w : lNodeCount(lStoreAppend hashes st w)=Datatypes.S(lNodeCount st).
Proof.
 unfold lNodeCount;cbn[lStoreAppend lPers lScr];destruct(lScratchOn st);
 rewrite l_table_push_count;lia.
Qed.
Theorem l_append_pers_count hashes st w : lTableCount(lPers(lStoreAppend hashes st w))=
 if lScratchOn st then lTableCount(lPers st)else Datatypes.S(lTableCount(lPers st)).
Proof. cbn[lStoreAppend lPers];destruct(lScratchOn st);[reflexivity|apply l_table_push_count]. Qed.
Theorem l_append_sized hashes st w :
 LTablesSized(lPers st) -> LTablesSized(lScr st) ->
 LTablesSized(lPers(lStoreAppend hashes st w)) /\ LTablesSized(lScr(lStoreAppend hashes st w)).
Proof.
 intros P S;cbn[lStoreAppend lPers lScr];destruct(lScratchOn st);split;
 try assumption;apply l_table_push_sized;assumption.
Qed.
Theorem l_append_cap hashes st w :
 (forall v,Z.of_nat(lTableSizeOf(lPers st)v)<=levelIndexCap) ->
 (forall v,Z.of_nat(lTableSizeOf(lScr st)v)<=levelIndexCap) -> lStoreCapOK st w ->
 (forall v,Z.of_nat(lTableSizeOf(lPers(lStoreAppend hashes st w))v)<=levelIndexCap) /\
 (forall v,Z.of_nat(lTableSizeOf(lScr(lStoreAppend hashes st w))v)<=levelIndexCap).
Proof.
 intros P S Cap;unfold lStoreCapOK in Cap;cbn[lStoreAppend lPers lScr].
 destruct(lScratchOn st);split;try assumption;apply l_table_push_cap;assumption.
Qed.

End AguaLArenaTypedLevelInternAppend.
Print Assumptions AguaLArenaTypedLevelInternAppend.l_append_view_inv.
Print Assumptions AguaLArenaTypedLevelInternAppend.l_append_derived_old.
Print Assumptions AguaLArenaTypedLevelInternAppend.l_append_derived_new.
Print Assumptions AguaLArenaTypedLevelInternAppend.l_append_cap.
