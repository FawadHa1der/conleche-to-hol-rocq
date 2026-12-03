(** Pinned LStore.intern, and the LStore part of the Monad.internLNode
    checked protocol. The persistent-first and scratch-enabled-only probes
    occur before the capacity test. Pure intern has the source's unguarded
    modular push; only a checked miss can return capacity failure.

    Full LWFAt, actual returned view/metadata, and canonical denotation are
    derived from concrete table proofs. Hash primitive realization, valid
    source String encoding, physical Nat-to-word bounds and enclosing
    LsStore/Store/Core invariants are not asserted by this module. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import Syntax X64Words AguaLArenaHandle AguaLArenaTable
 AguaLArenaTypedNameLevelStore AguaLArenaTypedLevelDenotation
 AguaLArenaTypedLevelRank AguaLArenaTypedLevelOperations AguaLArenaTypedLevelWF
 AguaLArenaTypedLevelInternTables AguaLArenaTypedLevelInternAppend AguaLArenaTypedLevelInternWF
 AguaLArenaTypedNameOperations AguaLArenaTypedNameDenotation.
Import ListNotations X64Words AguaLArenaHandle AguaLArenaTable
 AguaLArenaTypedNameLevelStore AguaLArenaTypedLevelDenotation
 AguaLArenaTypedLevelRank AguaLArenaTypedLevelOperations AguaLArenaTypedLevelWF
 AguaLArenaTypedLevelInternTables AguaLArenaTypedLevelInternAppend AguaLArenaTypedLevelInternWF
 AguaLArenaTypedNameOperations AguaLArenaTypedNameDenotation.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaTypedLevelIntern.

Definition lStoreIntern (hashes:NameHashPrimitives) (st:LStore) (v:LNodeView) : LStore*handle LevelKind :=
 match lTableFind(lPers st)v with
 | Some h=>(st,h)
 | None=>if lScratchOn st then
   match lTableFind(lScr st)v with
   | Some h=>(st,h)
   | None=>(lStoreAppend hashes st v,lStoreFresh st v)
   end
   else(lStoreAppend hashes st v,lStoreFresh st v)
 end.

Theorem l_intern_find_equation hashes st v : lStoreIntern hashes st v=
 match lStoreFind st v with
 | Some h=>(st,h)
 | None=>(lStoreAppend hashes st v,lStoreFresh st v)
 end.
Proof.
 unfold lStoreIntern,lStoreFind;destruct(lTableFind(lPers st)v);[reflexivity|].
 destruct(lScratchOn st);[destruct(lTableFind(lScr st)v)|];reflexivity.
Qed.

Definition lStoreInternChecked (hashes:NameHashPrimitives) (st:LStore) (v:LNodeView)
 : option(handle LevelKind*LStore) :=
 match lStoreFind st v with
 | Some h=>Some(h,st)
 | None=>if Z.of_nat(lTableSizeOf(lSelected st)v)<?levelIndexCap then
   let '(st',h):=lStoreIntern hashes st v in Some(h,st')
   else None
 end.

Definition LInternCapacity (st:LStore) (v:LNodeView) : Prop :=
 lStoreFind st v=None -> lStoreCapOK st v.
Definition lInternRank (st:LStore) (rank:handle LevelKind->nat) (v:LNodeView) :=
 match lStoreFind st v with Some _=>rank | None=>lAppendRank st rank end.

Theorem l_intern_wf_view hashes st rank v :
 LWFAt hashes st rank -> LViewOK st v -> LInternCapacity st v ->
 LWFAt hashes(fst(lStoreIntern hashes st v))(lInternRank st rank v) /\
 lStoreView(fst(lStoreIntern hashes st v))(snd(lStoreIntern hashes st v))=Some v.
Proof.
 intros WF Valid Capacity;rewrite l_intern_find_equation;unfold lInternRank.
 destruct(lStoreFind st v)as[h|]eqn:Find;cbn[fst snd].
 - split;[exact WF|exact(l_wf_find_view hashes st rank v h WF Find)].
 - pose proof(Capacity Find)as Cap;split.
   + exact(l_append_wf_miss hashes st rank v WF Valid Cap Find).
   + exact(l_append_new_view hashes st v Cap).
Qed.
Theorem l_intern_wf hashes st v :
 LStoreWF hashes st -> LViewOK st v -> lStoreCapOK st v ->
 LStoreWF hashes(fst(lStoreIntern hashes st v)).
Proof.
 intros[rank WF]Valid Cap;exists(lInternRank st rank v).
 exact(proj1(l_intern_wf_view hashes st rank v WF Valid(fun _=>Cap))).
Qed.
Theorem l_intern_view_mono hashes st w h v : lStoreView st h=Some v ->
 lStoreView(fst(lStoreIntern hashes st w))h=Some v.
Proof.
 intro View;rewrite l_intern_find_equation;destruct(lStoreFind st w);cbn[fst];
 [exact View|apply l_append_view_mono;exact View].
Qed.
Theorem l_intern_flag hashes st w : lScratchOn(fst(lStoreIntern hashes st w))=lScratchOn st.
Proof. rewrite l_intern_find_equation;destruct(lStoreFind st w);reflexivity. Qed.
Theorem l_intern_names hashes st w : lNames(fst(lStoreIntern hashes st w))=lNames st.
Proof. rewrite l_intern_find_equation;destruct(lStoreFind st w);reflexivity. Qed.
Theorem l_intern_count_mono hashes st w :
 (lNodeCount st<=lNodeCount(fst(lStoreIntern hashes st w)))%nat.
Proof.
 rewrite l_intern_find_equation;destruct(lStoreFind st w);cbn[fst];[lia|].
 rewrite l_append_count;lia.
Qed.
Theorem l_intern_derived_old hashes st rank w h : LWFAt hashes st rank -> LLive st h ->
 lStoreDerived(fst(lStoreIntern hashes st w))h=lStoreDerived st h.
Proof.
 intros WF Live;rewrite l_intern_find_equation;destruct(lStoreFind st w);cbn[fst];[reflexivity|].
 apply l_append_derived_old;
 [exact(l_wf_sized_p hashes st rank WF)|exact(l_wf_sized_s hashes st rank WF)|exact Live].
Qed.
Theorem l_intern_der_of_view hashes st rank w v : LWFAt hashes st rank -> LViewOK st v ->
 lStoreDerOfView hashes(fst(lStoreIntern hashes st w))v=lStoreDerOfView hashes st v.
Proof.
 intros WF Valid;apply l_der_of_view_congr.
 - intros c Child;exact(l_intern_derived_old hashes st rank w c WF(lvok_levels st v Valid c Child)).
 - intros n Child;rewrite l_intern_names;reflexivity.
Qed.
Theorem l_intern_metadata hashes st rank v :
 LWFAt hashes st rank -> LViewOK st v -> LInternCapacity st v ->
 lStoreDerived(fst(lStoreIntern hashes st v))(snd(lStoreIntern hashes st v))=
 lStoreDerOfView hashes st v.
Proof.
 intros WF Valid Cap;destruct(l_intern_wf_view hashes st rank v WF Valid Cap)as[After View].
 rewrite(l_wf_der_exact hashes(fst(lStoreIntern hashes st v))(lInternRank st rank v)After
  (snd(lStoreIntern hashes st v))v View).
 exact(l_intern_der_of_view hashes st rank v v WF Valid).
Qed.

(** A successful finite readback is transferred at precisely the same
    fuel. The separately proved rank theorem, not fuel shortening by
    assumption, then gives the destination's canonical readback. *)
Theorem l_denote_aux_view_mono st st' fuel : lNames st'=lNames st ->
 (forall h v,lStoreView st h=Some v -> lStoreView st' h=Some v) ->
 forall h level,lDenoteAux st fuel h=Some level -> lDenoteAux st' fuel h=Some level.
Proof.
 intros Names Mono;induction fuel as[|fuel IH];intros h level Read;[discriminate|].
 cbn[lDenoteAux]in Read|-*;destruct(lStoreView st h)as[v|]eqn:View;[|discriminate].
 rewrite(Mono h v View);destruct v as[|u|u v|u v|n];[exact Read| | | |].
 - destruct(lDenoteAux st fuel u)as[child|]eqn:Child;[|discriminate].
   rewrite(IH u child Child);exact Read.
 - destruct(lDenoteAux st fuel u)as[left|]eqn:Left;[|discriminate].
   destruct(lDenoteAux st fuel v)as[right|]eqn:Right;[|discriminate].
   rewrite(IH u left Left),(IH v right Right);exact Read.
 - destruct(lDenoteAux st fuel u)as[left|]eqn:Left;[|discriminate].
   destruct(lDenoteAux st fuel v)as[right|]eqn:Right;[|discriminate].
   rewrite(IH u left Left),(IH v right Right);exact Read.
 - rewrite Names;exact Read.
Qed.
Theorem l_intern_denote_old hashes st rank w h :
 LWFAt hashes st rank -> LViewOK st w -> LInternCapacity st w -> LLive st h ->
 lDenote(fst(lStoreIntern hashes st w))h=lDenote st h.
Proof.
 intros WF Valid Cap Live.
 destruct(l_denote_live st rank h(l_wf_rank hashes st rank WF)Live)as[name Read].
 destruct(l_intern_wf_view hashes st rank w WF Valid Cap)as[After View].
 pose proof(l_denote_aux_view_mono st(fst(lStoreIntern hashes st w))
  (Datatypes.S(lNodeCount st))(l_intern_names hashes st w)(l_intern_view_mono hashes st w)h name Read)as Transfer.
 pose proof(l_denote_aux_success_canonical(fst(lStoreIntern hashes st w))(lInternRank st rank w)
  (Datatypes.S(lNodeCount st))h name
  (l_wf_rank hashes(fst(lStoreIntern hashes st w))(lInternRank st rank w)After)Transfer)as Result.
 rewrite Read;exact Result.
Qed.
Theorem l_intern_denote_view hashes st rank w v :
 LWFAt hashes st rank -> LViewOK st w -> LInternCapacity st w -> LViewOK st v ->
 lDenoteView(fst(lStoreIntern hashes st w))v=lDenoteView st v.
Proof.
 intros WF Valid Cap ValidV;destruct v as[|u|u v|u v|n];cbn[lDenoteView];[reflexivity| | | |].
 - rewrite(l_intern_denote_old hashes st rank w u WF Valid Cap(lvok_levels st(LSuccView u)ValidV u(or_introl eq_refl)));reflexivity.
 - rewrite(l_intern_denote_old hashes st rank w u WF Valid Cap(lvok_levels st(LMaxView u v)ValidV u(or_introl eq_refl))),
    (l_intern_denote_old hashes st rank w v WF Valid Cap(lvok_levels st(LMaxView u v)ValidV v(or_intror(or_introl eq_refl))));reflexivity.
 - rewrite(l_intern_denote_old hashes st rank w u WF Valid Cap(lvok_levels st(LIMaxView u v)ValidV u(or_introl eq_refl))),
    (l_intern_denote_old hashes st rank w v WF Valid Cap(lvok_levels st(LIMaxView u v)ValidV v(or_intror(or_introl eq_refl))));reflexivity.
 - rewrite l_intern_names;reflexivity.
Qed.
Theorem l_intern_denotation hashes st rank v :
 LWFAt hashes st rank -> LViewOK st v -> LInternCapacity st v ->
 lDenote(fst(lStoreIntern hashes st v))(snd(lStoreIntern hashes st v))=lDenoteView st v.
Proof.
 intros WF Valid Cap;destruct(l_intern_wf_view hashes st rank v WF Valid Cap)as[After View].
 rewrite(l_denote_unfold(fst(lStoreIntern hashes st v))(lInternRank st rank v)
  (snd(lStoreIntern hashes st v))v
  (l_wf_rank hashes(fst(lStoreIntern hashes st v))(lInternRank st rank v)After)View).
 exact(l_intern_denote_view hashes st rank v v WF Valid Cap Valid).
Qed.
Theorem l_intern_denotes hashes st rank v :
 LWFAt hashes st rank -> LViewOK st v -> LInternCapacity st v ->
 exists name,lDenote(fst(lStoreIntern hashes st v))(snd(lStoreIntern hashes st v))=Some name.
Proof.
 intros WF Valid Cap;destruct(l_intern_wf_view hashes st rank v WF Valid Cap)as[After View].
 apply l_denote_live with(rank:=lInternRank st rank v).
 - exact(l_wf_rank hashes(fst(lStoreIntern hashes st v))(lInternRank st rank v)After).
 - exists v;exact View.
Qed.

Theorem l_checked_hit hashes st v h : lStoreFind st v=Some h ->
 lStoreInternChecked hashes st v=Some(h,st).
Proof. intro Hit;unfold lStoreInternChecked;rewrite Hit;reflexivity. Qed.
Theorem l_checked_miss hashes st v : lStoreFind st v=None -> lStoreCapOK st v ->
 lStoreInternChecked hashes st v=Some(lStoreFresh st v,lStoreAppend hashes st v).
Proof.
 intros Miss Cap;unfold lStoreInternChecked;rewrite Miss.
 assert(Room:(Z.of_nat(lTableSizeOf(lSelected st)v)<?levelIndexCap)=true)
  by(apply Z.ltb_lt;exact Cap).
 rewrite Room,l_intern_find_equation,Miss;reflexivity.
Qed.
Theorem l_checked_failure_iff hashes st v : lStoreInternChecked hashes st v=None <->
 lStoreFind st v=None /\ levelIndexCap<=Z.of_nat(lTableSizeOf(lSelected st)v).
Proof.
 unfold lStoreInternChecked;destruct(lStoreFind st v)eqn:Find.
 - split;[discriminate|intros[Bad _];discriminate].
 - rewrite l_intern_find_equation,Find.
   destruct(Z.of_nat(lTableSizeOf(lSelected st)v)<?levelIndexCap)eqn:Room.
   + apply Z.ltb_lt in Room;split;[discriminate|intros[_ Full];lia].
   + apply Z.ltb_ge in Room;split;[intros _;split;[reflexivity|exact Room]|intros _;reflexivity].
Qed.
Theorem l_checked_result hashes st v h st' : lStoreInternChecked hashes st v=Some(h,st') ->
 lStoreIntern hashes st v=(st',h) /\ LInternCapacity st v.
Proof.
 unfold lStoreInternChecked;destruct(lStoreFind st v)as[found|]eqn:Find.
 - intro Run;injection Run as Same State;subst found st';split.
   + rewrite l_intern_find_equation,Find;reflexivity.
   + intro Miss;rewrite Find in Miss;discriminate.
 - destruct(Z.of_nat(lTableSizeOf(lSelected st)v)<?levelIndexCap)eqn:Room;[|discriminate].
   destruct(lStoreIntern hashes st v)as[after returned]eqn:Intern;intro Run.
   injection Run as Same State;subst returned after;split;[reflexivity|].
   intros _;apply Z.ltb_lt in Room;exact Room.
Qed.
Theorem l_checked_spec hashes st rank v h st' :
 LWFAt hashes st rank -> LViewOK st v -> lStoreInternChecked hashes st v=Some(h,st') ->
 LWFAt hashes st'(lInternRank st rank v) /\ lStoreView st' h=Some v /\
 lStoreDerived st' h=lStoreDerOfView hashes st v /\
 lDenote st' h=lDenoteView st v /\ (exists name,lDenote st' h=Some name) /\
 (forall i u,lStoreView st i=Some u -> lStoreView st' i=Some u) /\
 (forall i,LLive st i -> lDenote st' i=lDenote st i) /\ lNames st'=lNames st /\ lScratchOn st'=lScratchOn st.
Proof.
 intros WF Valid Run;destruct(l_checked_result hashes st v h st' Run)as[Intern Cap].
 pose proof(l_intern_wf_view hashes st rank v WF Valid Cap)as[After View].
 pose proof(l_intern_metadata hashes st rank v WF Valid Cap)as Der.
 pose proof(l_intern_denotation hashes st rank v WF Valid Cap)as Denote.
 pose proof(l_intern_denotes hashes st rank v WF Valid Cap)as Total.
 pose proof(l_intern_view_mono hashes st v)as Mono.
 pose proof(l_intern_denote_old hashes st rank v)as Old.
 pose proof(l_intern_flag hashes st v)as Flag.
 pose proof(l_intern_names hashes st v)as Names.
 rewrite Intern in After,View,Der,Denote,Total,Mono,Old,Flag,Names;cbn[fst snd]in *.
 split;[exact After|split;[exact View|split;[exact Der|split;[exact Denote|]]]].
 split;[exact Total|split;[exact Mono|split;[|split;[exact Names|exact Flag]]]].
 intros i Live;exact(Old i WF Valid Cap Live).
Qed.

End AguaLArenaTypedLevelIntern.
Print Assumptions AguaLArenaTypedLevelIntern.l_intern_wf_view.
Print Assumptions AguaLArenaTypedLevelIntern.l_intern_metadata.
Print Assumptions AguaLArenaTypedLevelIntern.l_intern_denotation.
Print Assumptions AguaLArenaTypedLevelIntern.l_checked_failure_iff.
Print Assumptions AguaLArenaTypedLevelIntern.l_checked_spec.
