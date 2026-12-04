(** Source-only persistent NStore operations and concrete table facts.
    Persistent lookup never probes the scratch cons table. The original
    scratch tables and flag are retained, including a possible scratch hit.
    No well-formedness is asserted of the temporary flag-cleared image.
    Compilation, kernel checking and physical-call composition are pending. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaLArenaHandle AguaLArenaHandleFields AguaLArenaTable
 AguaLArenaTypedNameLevelStore AguaLArenaTypedNameProjection AguaLArenaTypedNameRank
 AguaLArenaTypedNameOperations AguaLArenaTypedNameInternTables AguaLArenaTypedNameInternAppend
 AguaLArenaTypedNameIntern AguaLArenaNameReflag.
Import ListNotations X64Words AguaLArenaHandle AguaLArenaHandleFields AguaLArenaTable
 AguaLArenaTypedNameLevelStore AguaLArenaTypedNameProjection AguaLArenaTypedNameRank
 AguaLArenaTypedNameOperations AguaLArenaTypedNameInternTables AguaLArenaTypedNameInternAppend
 AguaLArenaTypedNameIntern AguaLArenaNameReflag.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaTypedNamePersistentOps.

Definition nPersistentFresh (st:NStore)(v:NNodeView):handle NameKind:=
 nFreshHandle(nPers st)v(HW 0).
Definition nPersistentAppend (hashes:NameHashPrimitives)(st:NStore)(v:NNodeView):NStore:=
 MakeNStore(nTablePush(nPers st)v(nStoreDerOfView hashes st v)(nPersistentFresh st v))
  (nScr st)(nScratchOn st).
Definition nPersistentIntern (hashes:NameHashPrimitives)(st:NStore)(v:NNodeView):NStore*handle NameKind:=
 match nTableFind(nPers st)v with
 |Some h=>(st,h)
 |None=>(nPersistentAppend hashes st v,nPersistentFresh st v)end.
Definition nPersistentCapOK (st:NStore)(v:NNodeView):Prop:=
 Z.of_nat(nTableSizeOf(nPers st)v)<nameIndexCap.
Definition nPersistentInternChecked (hashes:NameHashPrimitives)(st:NStore)(v:NNodeView)
 :option(handle NameKind*NStore):=
 match nTableFind(nPers st)v with
 |Some h=>Some(h,st)
 |None=>if Z.of_nat(nTableSizeOf(nPers st)v)<?nameIndexCap
   then Some(nPersistentFresh st v,nPersistentAppend hashes st v)else None end.
Definition NViewPersistent (v:NNodeView):Prop:=forall c,In c(nChildren v)->persistent c=true.
Definition nPersistentAppendRank (st:NStore)(rank:handle NameKind->nat)(h:handle NameKind):nat:=
 match nStoreView st h with Some _=>rank h|None=>nTableCount(nPers st)end.
Definition nPersistentInternRank (st:NStore)(rank:handle NameKind->nat)(v:NNodeView):handle NameKind->nat:=
 match nTableFind(nPers st)v with Some _=>rank|None=>nPersistentAppendRank st rank end.

Lemma n_persistent_tier:0<=HU(HW 0)<2.
Proof. rewrite HU_HW;cbn;lia. Qed.
Lemma n_persistent_fresh_persistent st v:nPersistentCapOK st v->persistent(nPersistentFresh st v)=true.
Proof.
 intro Cap;destruct(n_fresh_fields(nPers st)v(HW 0)n_persistent_tier Cap)as[Wide[Tag[Tier Index]]].
 unfold persistent,nPersistentFresh;rewrite Tier,HU_HW;reflexivity.
Qed.
Lemma n_persistent_fresh_absent st v:nPersistentCapOK st v->nStoreView st(nPersistentFresh st v)=None.
Proof.
 intro Cap;unfold nStoreView;rewrite(n_persistent_fresh_persistent st v Cap).
 exact(n_at_new_absent(nPers st)v(nPersistentFresh st v)
  (n_fresh_at_new(nPers st)v(HW 0)n_persistent_tier Cap)).
Qed.
Lemma n_persistent_append_new_view hashes st v:nPersistentCapOK st v->
 nStoreView(nPersistentAppend hashes st v)(nPersistentFresh st v)=Some v.
Proof.
 intro Cap;unfold nStoreView;rewrite(n_persistent_fresh_persistent st v Cap).
 cbn[nPersistentAppend nPers];rewrite n_table_get_push.
 rewrite(n_fresh_at_new(nPers st)v(HW 0)n_persistent_tier Cap);reflexivity.
Qed.
Lemma n_persistent_append_view_mono hashes st v h old:nStoreView st h=Some old->
 nStoreView(nPersistentAppend hashes st v)h=Some old.
Proof.
 unfold nStoreView;cbn[nPersistentAppend nPers nScr nScratchOn].
 destruct(persistent h);intro View;[eapply n_table_push_mono;exact View|exact View].
Qed.
Lemma n_persistent_append_live_mono hashes st v h:NLive st h->NLive(nPersistentAppend hashes st v)h.
Proof. intros[old View];exists old;eapply n_persistent_append_view_mono;exact View. Qed.
Lemma n_persistent_append_view_inv hashes st v h out:nPersistentCapOK st v->
 nStoreView(nPersistentAppend hashes st v)h=Some out->
 nStoreView st h=Some out \/ (h=nPersistentFresh st v /\ out=v).
Proof.
 intros Cap View;unfold nStoreView in View|-*;cbn[nPersistentAppend nPers nScr nScratchOn]in View.
 destruct(persistent h)eqn:Pers;[|left;exact View].
 destruct(n_table_push_inv(nPers st)v(nStoreDerOfView hashes st v)(nPersistentFresh st v)h out View)
 as[Old|[At Same]];[left;exact Old|right;split;[|exact Same]].
 apply n_at_new_handle.
 - exact n_persistent_tier.
 - exact Cap.
 - eapply n_table_get_narrow;exact View.
 - exact At.
 - rewrite(n_persistent_fresh_persistent st v Cap);exact Pers.
Qed.
Lemma n_persistent_append_derived_old hashes st v h:
 NTablesSized(nPers st)->NLive st h->
 nStoreDerived(nPersistentAppend hashes st v)h=nStoreDerived st h.
Proof.
 intros Sized[old View];unfold nStoreDerived,nStoreView in *;
 cbn[nPersistentAppend nPers nScr nScratchOn];destruct(persistent h);[|reflexivity].
 eapply n_table_push_derived_old;[exact Sized|exact View].
Qed.
Lemma n_persistent_append_derived_new hashes st v:
 NTablesSized(nPers st)->nPersistentCapOK st v->
 nStoreDerived(nPersistentAppend hashes st v)(nPersistentFresh st v)=nStoreDerOfView hashes st v.
Proof.
 intros Sized Cap;unfold nStoreDerived;rewrite(n_persistent_fresh_persistent st v Cap).
 exact(n_table_push_derived_new(nPers st)v(nStoreDerOfView hashes st v)(HW 0)Sized n_persistent_tier Cap).
Qed.
Lemma n_persistent_append_der_of_view hashes st v out:
 NTablesSized(nPers st)->NViewOK st out->
 nStoreDerOfView hashes(nPersistentAppend hashes st v)out=nStoreDerOfView hashes st out.
Proof.
 intros Sized Valid;apply n_der_of_view_congr;intros c Child.
 apply n_persistent_append_derived_old;[exact Sized|exact(Valid c Child)].
Qed.
Lemma n_persistent_append_find hashes st v out:
 nTableFind(nPers(nPersistentAppend hashes st v))out=
 if nViewEq out v then Some(nPersistentFresh st v)else nTableFind(nPers st)out.
Proof. apply n_table_find_push. Qed.
Lemma n_persistent_append_count hashes st v:
 nTableCount(nPers(nPersistentAppend hashes st v))=Datatypes.S(nTableCount(nPers st)).
Proof. apply n_table_push_count. Qed.
Lemma n_persistent_append_node_count hashes st v:
 nNodeCount(nPersistentAppend hashes st v)=Datatypes.S(nNodeCount st).
Proof. unfold nNodeCount;rewrite n_persistent_append_count;cbn[nPersistentAppend nScr];lia. Qed.
Lemma n_persistent_append_sized hashes st v:NTablesSized(nPers st)->
 NTablesSized(nPers(nPersistentAppend hashes st v)).
Proof. apply n_table_push_sized. Qed.
Lemma n_persistent_append_cap hashes st v:
 (forall out,Z.of_nat(nTableSizeOf(nPers st)out)<=nameIndexCap)->nPersistentCapOK st v->
 forall out,Z.of_nat(nTableSizeOf(nPers(nPersistentAppend hashes st v))out)<=nameIndexCap.
Proof. apply n_table_push_cap. Qed.
Lemma n_persistent_rank_old st rank h:NLive st h->nPersistentAppendRank st rank h=rank h.
Proof. intros[v View];unfold nPersistentAppendRank;rewrite View;reflexivity. Qed.
Lemma n_persistent_rank_new st rank v:nPersistentCapOK st v->
 nPersistentAppendRank st rank(nPersistentFresh st v)=nTableCount(nPers st).
Proof. intro Cap;unfold nPersistentAppendRank;rewrite(n_persistent_fresh_absent st v Cap);reflexivity. Qed.

(** Pure equations, with no WF premise on the off image. *)
Lemma n_persistent_der_reflag hashes st v:NViewPersistent v->
 nStoreDerOfView hashes(nReflag st false)v=nStoreDerOfView hashes st v.
Proof.
 intro Persistent;apply n_der_of_view_congr;intros c Child.
 apply n_reflag_persistent_derived;exact(Persistent c Child).
Qed.
Lemma n_persistent_append_flag_image hashes st v:NViewPersistent v->
 nReflag(nStoreAppend hashes(nReflag st false)v)(nScratchOn st)=nPersistentAppend hashes st v.
Proof.
 intro Persistent;unfold nStoreAppend,nStoreFresh,nSelected,nReflag;
 cbn[nScratchOn nPers nScr].
 change(MakeNStore(nTablePush(nPers st)v(nStoreDerOfView hashes(nReflag st false)v)
  (nPersistentFresh st v))(nScr st)(nScratchOn st)=nPersistentAppend hashes st v).
 rewrite(n_persistent_der_reflag hashes st v Persistent);reflexivity.
Qed.
Theorem n_persistent_checked_flag_image hashes st v:NViewPersistent v->
 nPersistentInternChecked hashes st v=
 option_map(fun result=>let '(h,offAfter):=result in(h,nReflag offAfter(nScratchOn st)))
  (nStoreInternChecked hashes(nReflag st false)v).
Proof.
 intro Persistent;unfold nPersistentInternChecked,nStoreInternChecked,nStoreFind.
 cbn[nReflag nPers nScratchOn nSelected].
 destruct(nTableFind(nPers st)v)as[h|]eqn:Find.
 - cbn[option_map];destruct st;reflexivity.
 - destruct(Z.of_nat(nTableSizeOf(nPers st)v)<?nameIndexCap)eqn:Cap;[|reflexivity].
   unfold nStoreIntern;cbn[nReflag nPers nScratchOn];rewrite Find.
   change(Some(nPersistentFresh st v,nPersistentAppend hashes st v)=
    Some(nPersistentFresh st v,nReflag(nStoreAppend hashes(nReflag st false)v)(nScratchOn st))).
   rewrite(n_persistent_append_flag_image hashes st v Persistent);reflexivity.
Qed.
Theorem n_persistent_checked_from_off hashes st v h offAfter:NViewPersistent v->
 nStoreInternChecked hashes(nReflag st false)v=Some(h,offAfter)->
 nPersistentInternChecked hashes st v=Some(h,nReflag offAfter(nScratchOn st)).
Proof. intros Persistent Result;rewrite(n_persistent_checked_flag_image hashes st v Persistent),Result;reflexivity. Qed.
Theorem n_persistent_checked_scratch hashes st v h after:
 nPersistentInternChecked hashes st v=Some(h,after)->nScr after=nScr st /\ nScratchOn after=nScratchOn st.
Proof.
 unfold nPersistentInternChecked;destruct(nTableFind(nPers st)v)as[found|];
 [|destruct(Z.of_nat(nTableSizeOf(nPers st)v)<?nameIndexCap)];
 intro Result;try discriminate;injection Result as Handle Store;subst after;split;reflexivity.
Qed.
Theorem n_persistent_checked_result hashes st v h after:
 nPersistentInternChecked hashes st v=Some(h,after)->nPersistentIntern hashes st v=(after,h).
Proof.
 unfold nPersistentInternChecked,nPersistentIntern;destruct(nTableFind(nPers st)v)as[found|];
 [|destruct(Z.of_nat(nTableSizeOf(nPers st)v)<?nameIndexCap)];
 intro Result;try discriminate;inversion Result;reflexivity.
Qed.

End AguaLArenaTypedNamePersistentOps.
Print Assumptions AguaLArenaTypedNamePersistentOps.n_persistent_append_view_inv.
Print Assumptions AguaLArenaTypedNamePersistentOps.n_persistent_append_derived_new.
Print Assumptions AguaLArenaTypedNamePersistentOps.n_persistent_checked_flag_image.
Print Assumptions AguaLArenaTypedNamePersistentOps.n_persistent_checked_from_off.
