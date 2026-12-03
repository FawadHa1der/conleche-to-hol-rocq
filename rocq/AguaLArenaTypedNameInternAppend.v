(** The actual miss branch of pinned NStore.intern. Both complete table
    tiers, the scratch flag, and all source child/hash inputs are retained.
    This module proves concrete append equations; it does not assume an
    abstract extension relation or an interner-correctness premise. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaLArenaHandle AguaLArenaHandleFields
 AguaLArenaTable AguaLArenaTypedNameLevelStore AguaLArenaTypedNameProjection
 AguaLArenaTypedNameRank AguaLArenaTypedNameOperations AguaLArenaTypedNameInternTables.
Import ListNotations X64Words AguaLArenaHandle AguaLArenaHandleFields AguaLArenaTable
 AguaLArenaTypedNameLevelStore AguaLArenaTypedNameProjection AguaLArenaTypedNameRank
 AguaLArenaTypedNameOperations AguaLArenaTypedNameInternTables.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaTypedNameInternAppend.

Definition nSelected (st:NStore) : NTables := if nScratchOn st then nScr st else nPers st.
Definition nStoreFresh (st:NStore) (v:NNodeView) : handle NameKind :=
 nFreshHandle(nSelected st)v(HW(if nScratchOn st then 1 else 0)).
Definition nStoreAppend (hashes:NameHashPrimitives) (st:NStore) (v:NNodeView) : NStore :=
 let h:=nStoreFresh st v in let d:=nStoreDerOfView hashes st v in
 MakeNStore
  (if nScratchOn st then nPers st else nTablePush(nPers st)v d h)
  (if nScratchOn st then nTablePush(nScr st)v d h else nScr st)
  (nScratchOn st).

Definition NViewOK (st:NStore) (v:NNodeView) : Prop :=
 forall c,In c(nChildren v)->NLive st c.

Lemma n_selected_tier st : HU(HW(if nScratchOn st then 1 else 0))=
 if nScratchOn st then 1 else 0.
Proof. destruct(nScratchOn st);rewrite HU_HW;reflexivity. Qed.
Lemma n_selected_tier_bound st : 0<=HU(HW(if nScratchOn st then 1 else 0))<2.
Proof. rewrite n_selected_tier;destruct(nScratchOn st);lia. Qed.
Theorem n_store_fresh_persistent st w : nStoreCapOK st w ->
 persistent(nStoreFresh st w)=negb(nScratchOn st).
Proof.
 intro Cap;destruct(n_fresh_fields(nSelected st)w(HW(if nScratchOn st then 1 else 0))
  (n_selected_tier_bound st)Cap)as[Wide[Tag[Tier Index]]].
 unfold persistent,nStoreFresh;rewrite Tier,n_selected_tier;destruct(nScratchOn st);reflexivity.
Qed.
Theorem n_store_fresh_absent st w : nStoreCapOK st w -> nStoreView st(nStoreFresh st w)=None.
Proof.
 intro Cap;pose proof(n_fresh_at_new(nSelected st)w(HW(if nScratchOn st then 1 else 0))
  (n_selected_tier_bound st)Cap)as At.
 change(nAtNew(nSelected st)w(nStoreFresh st w)=true)in At.
 pose proof(n_at_new_absent(nSelected st)w(nStoreFresh st w)At)as Absent.
 unfold nStoreView;rewrite(n_store_fresh_persistent st w Cap).
 unfold nSelected in Absent;destruct(nScratchOn st);exact Absent.
Qed.
Theorem n_append_flag hashes st w : nScratchOn(nStoreAppend hashes st w)=nScratchOn st.
Proof. reflexivity. Qed.
Theorem n_append_new_view hashes st w : nStoreCapOK st w ->
 nStoreView(nStoreAppend hashes st w)(nStoreFresh st w)=Some w.
Proof.
 intro Cap;pose proof(n_fresh_at_new(nSelected st)w(HW(if nScratchOn st then 1 else 0))
  (n_selected_tier_bound st)Cap)as At.
 change(nAtNew(nSelected st)w(nStoreFresh st w)=true)in At.
 unfold nStoreView;rewrite(n_store_fresh_persistent st w Cap).
 cbn[nStoreAppend nPers nScr nScratchOn].
 unfold nSelected in At;destruct(nScratchOn st);cbn[negb];
 rewrite n_table_get_push,At;reflexivity.
Qed.
Theorem n_append_view_mono hashes st w h v : nStoreView st h=Some v ->
 nStoreView(nStoreAppend hashes st w)h=Some v.
Proof.
 unfold nStoreView;cbn[nStoreAppend nPers nScr nScratchOn].
 destruct(persistent h);destruct(nScratchOn st);intro View;
 try exact View;try discriminate;eapply n_table_push_mono;exact View.
Qed.
Theorem n_append_live_mono hashes st w h : NLive st h -> NLive(nStoreAppend hashes st w)h.
Proof. intros[v View];exists v;eapply n_append_view_mono;exact View. Qed.

Theorem n_append_view_inv hashes st w h v : nStoreCapOK st w ->
 nStoreView(nStoreAppend hashes st w)h=Some v ->
 nStoreView st h=Some v \/ (h=nStoreFresh st w /\ v=w).
Proof.
 intros Cap View.
 assert(NewPers:persistent(nStoreFresh st w)=negb(nScratchOn st))by(apply n_store_fresh_persistent;exact Cap).
 assert(Ext:forall tb,
  tb=nSelected st -> nTableGet(nTablePush tb w(nStoreDerOfView hashes st w)(nStoreFresh st w))h=Some v ->
  persistent h=persistent(nStoreFresh st w) ->
  nTableGet tb h=Some v \/ (h=nStoreFresh st w /\ v=w)).
 { intros tb Selected Get Tier.
   destruct(n_table_push_inv tb w(nStoreDerOfView hashes st w)(nStoreFresh st w)h v Get)as[Old|[At Same]].
   - left;exact Old.
   - right;split;[|exact Same];subst tb;unfold nStoreFresh.
     apply n_at_new_handle.
     + apply n_selected_tier_bound.
     + exact Cap.
     + eapply n_table_get_narrow;exact Get.
     + exact At.
     + exact Tier. }
 unfold nStoreView in View|-*;cbn[nStoreAppend nPers nScr nScratchOn]in View.
 destruct(persistent h)eqn:Pers;destruct(nScratchOn st)eqn:On;try(left;exact View);try discriminate.
 - destruct(Ext(nPers st)ltac:(unfold nSelected;rewrite On;reflexivity)View
    ltac:(rewrite NewPers;rewrite ?On,?Pers;reflexivity))as[Old|New];[left;exact Old|right;exact New].
 - destruct(Ext(nScr st)ltac:(unfold nSelected;rewrite On;reflexivity)View
    ltac:(rewrite NewPers;rewrite ?On,?Pers;reflexivity))as[Old|New];[left;exact Old|right;exact New].
Qed.

Theorem n_append_derived_old hashes st w h :
 NTablesSized(nPers st) -> NTablesSized(nScr st) -> NLive st h ->
 nStoreDerived(nStoreAppend hashes st w)h=nStoreDerived st h.
Proof.
 intros SizedP SizedS[v View];unfold nStoreDerived,nStoreView in *;
 cbn[nStoreAppend nPers nScr nScratchOn].
 destruct(persistent h);destruct(nScratchOn st);try reflexivity;try discriminate;
 eapply n_table_push_derived_old;[exact SizedP|exact View|exact SizedS|exact View].
Qed.
Theorem n_append_derived_new hashes st w :
 NTablesSized(nPers st) -> NTablesSized(nScr st) -> nStoreCapOK st w ->
 nStoreDerived(nStoreAppend hashes st w)(nStoreFresh st w)=nStoreDerOfView hashes st w.
Proof.
 intros SizedP SizedS Cap.
 assert(Sized:NTablesSized(nSelected st))by(unfold nSelected;destruct(nScratchOn st);assumption).
 pose proof(n_table_push_derived_new(nSelected st)w(nStoreDerOfView hashes st w)
  (HW(if nScratchOn st then 1 else 0))Sized(n_selected_tier_bound st)Cap)as Der.
 cbn[nTablesPush fst snd]in Der.
 change(nTableDerAt(nTablePush(nSelected st)w(nStoreDerOfView hashes st w)(nStoreFresh st w))
  (nStoreFresh st w)=nStoreDerOfView hashes st w)in Der.
 unfold nStoreDerived;rewrite(n_store_fresh_persistent st w Cap).
 cbn[nStoreAppend nPers nScr nScratchOn];unfold nSelected in Der;
 destruct(nScratchOn st);exact Der.
Qed.
Theorem n_append_der_of_view hashes st w v :
 NTablesSized(nPers st) -> NTablesSized(nScr st) -> NViewOK st v ->
 nStoreDerOfView hashes(nStoreAppend hashes st w)v=nStoreDerOfView hashes st v.
Proof.
 intros SizedP SizedS Valid;apply n_der_of_view_congr;intros c Child.
 apply n_append_derived_old;[exact SizedP|exact SizedS|apply Valid;exact Child].
Qed.

Theorem n_append_find_p hashes st w v :
 nTableFind(nPers(nStoreAppend hashes st w))v=
 if nScratchOn st then nTableFind(nPers st)v else
 if nViewEq v w then Some(nStoreFresh st w)else nTableFind(nPers st)v.
Proof. cbn[nStoreAppend nPers];destruct(nScratchOn st);[reflexivity|apply n_table_find_push]. Qed.
Theorem n_append_find_s hashes st w v :
 nTableFind(nScr(nStoreAppend hashes st w))v=
 if nScratchOn st then
  if nViewEq v w then Some(nStoreFresh st w)else nTableFind(nScr st)v
 else nTableFind(nScr st)v.
Proof. cbn[nStoreAppend nScr];destruct(nScratchOn st);[apply n_table_find_push|reflexivity]. Qed.
Theorem n_append_count hashes st w : nNodeCount(nStoreAppend hashes st w)=Datatypes.S(nNodeCount st).
Proof.
 unfold nNodeCount;cbn[nStoreAppend nPers nScr];destruct(nScratchOn st);
 rewrite n_table_push_count;lia.
Qed.
Theorem n_append_pers_count hashes st w : nTableCount(nPers(nStoreAppend hashes st w))=
 if nScratchOn st then nTableCount(nPers st)else Datatypes.S(nTableCount(nPers st)).
Proof. cbn[nStoreAppend nPers];destruct(nScratchOn st);[reflexivity|apply n_table_push_count]. Qed.
Theorem n_append_sized hashes st w :
 NTablesSized(nPers st) -> NTablesSized(nScr st) ->
 NTablesSized(nPers(nStoreAppend hashes st w)) /\ NTablesSized(nScr(nStoreAppend hashes st w)).
Proof.
 intros P S;cbn[nStoreAppend nPers nScr];destruct(nScratchOn st);split;
 try assumption;apply n_table_push_sized;assumption.
Qed.
Theorem n_append_cap hashes st w :
 (forall v,Z.of_nat(nTableSizeOf(nPers st)v)<=nameIndexCap) ->
 (forall v,Z.of_nat(nTableSizeOf(nScr st)v)<=nameIndexCap) -> nStoreCapOK st w ->
 (forall v,Z.of_nat(nTableSizeOf(nPers(nStoreAppend hashes st w))v)<=nameIndexCap) /\
 (forall v,Z.of_nat(nTableSizeOf(nScr(nStoreAppend hashes st w))v)<=nameIndexCap).
Proof.
 intros P S Cap;unfold nStoreCapOK in Cap;cbn[nStoreAppend nPers nScr].
 destruct(nScratchOn st);split;try assumption;apply n_table_push_cap;assumption.
Qed.

End AguaLArenaTypedNameInternAppend.
Print Assumptions AguaLArenaTypedNameInternAppend.n_append_view_inv.
Print Assumptions AguaLArenaTypedNameInternAppend.n_append_derived_old.
Print Assumptions AguaLArenaTypedNameInternAppend.n_append_derived_new.
Print Assumptions AguaLArenaTypedNameInternAppend.n_append_cap.
