(** Pinned NStore.intern, and the NStore part of the Monad.internNNode
    checked protocol. The persistent-first and scratch-enabled-only probes
    occur before the capacity test. Pure intern has the source's unguarded
    modular push; only a checked miss can return capacity failure.

    Full NWFAt, actual returned view/metadata, and canonical denotation are
    derived from concrete table proofs. Hash primitive realization, valid
    source String encoding, physical Nat-to-word bounds and enclosing
    LStore/Store/Core invariants are not asserted by this module. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import Syntax X64Words AguaLArenaHandle AguaLArenaTable
 AguaLArenaTypedNameLevelStore AguaLArenaTypedNameProjection AguaLArenaTypedNameDenotation
 AguaLArenaTypedNameRank AguaLArenaTypedNameOperations AguaLArenaTypedNameWF
 AguaLArenaTypedNameInternTables AguaLArenaTypedNameInternAppend AguaLArenaTypedNameInternWF.
Import ListNotations X64Words AguaLArenaHandle AguaLArenaTable
 AguaLArenaTypedNameLevelStore AguaLArenaTypedNameProjection AguaLArenaTypedNameDenotation
 AguaLArenaTypedNameRank AguaLArenaTypedNameOperations AguaLArenaTypedNameWF
 AguaLArenaTypedNameInternTables AguaLArenaTypedNameInternAppend AguaLArenaTypedNameInternWF.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaTypedNameIntern.

Definition nStoreIntern (hashes:NameHashPrimitives) (st:NStore) (v:NNodeView) : NStore*handle NameKind :=
 match nTableFind(nPers st)v with
 | Some h=>(st,h)
 | None=>if nScratchOn st then
   match nTableFind(nScr st)v with
   | Some h=>(st,h)
   | None=>(nStoreAppend hashes st v,nStoreFresh st v)
   end
   else(nStoreAppend hashes st v,nStoreFresh st v)
 end.

Theorem n_intern_find_equation hashes st v : nStoreIntern hashes st v=
 match nStoreFind st v with
 | Some h=>(st,h)
 | None=>(nStoreAppend hashes st v,nStoreFresh st v)
 end.
Proof.
 unfold nStoreIntern,nStoreFind;destruct(nTableFind(nPers st)v);[reflexivity|].
 destruct(nScratchOn st);[destruct(nTableFind(nScr st)v)|];reflexivity.
Qed.

Definition nStoreInternChecked (hashes:NameHashPrimitives) (st:NStore) (v:NNodeView)
 : option(handle NameKind*NStore) :=
 match nStoreFind st v with
 | Some h=>Some(h,st)
 | None=>if Z.of_nat(nTableSizeOf(nSelected st)v)<?nameIndexCap then
   let '(st',h):=nStoreIntern hashes st v in Some(h,st')
   else None
 end.

Definition NInternCapacity (st:NStore) (v:NNodeView) : Prop :=
 nStoreFind st v=None -> nStoreCapOK st v.
Definition nInternRank (st:NStore) (rank:handle NameKind->nat) (v:NNodeView) :=
 match nStoreFind st v with Some _=>rank | None=>nAppendRank st rank end.

Theorem n_intern_wf_view hashes st rank v :
 NWFAt hashes st rank -> NViewOK st v -> NInternCapacity st v ->
 NWFAt hashes(fst(nStoreIntern hashes st v))(nInternRank st rank v) /\
 nStoreView(fst(nStoreIntern hashes st v))(snd(nStoreIntern hashes st v))=Some v.
Proof.
 intros WF Valid Capacity;rewrite n_intern_find_equation;unfold nInternRank.
 destruct(nStoreFind st v)as[h|]eqn:Find;cbn[fst snd].
 - split;[exact WF|exact(n_wf_find_view hashes st rank v h WF Find)].
 - pose proof(Capacity Find)as Cap;split.
   + exact(n_append_wf_miss hashes st rank v WF Valid Cap Find).
   + exact(n_append_new_view hashes st v Cap).
Qed.
Theorem n_intern_wf hashes st v :
 NStoreWF hashes st -> NViewOK st v -> nStoreCapOK st v ->
 NStoreWF hashes(fst(nStoreIntern hashes st v)).
Proof.
 intros[rank WF]Valid Cap;exists(nInternRank st rank v).
 exact(proj1(n_intern_wf_view hashes st rank v WF Valid(fun _=>Cap))).
Qed.
Theorem n_intern_view_mono hashes st w h v : nStoreView st h=Some v ->
 nStoreView(fst(nStoreIntern hashes st w))h=Some v.
Proof.
 intro View;rewrite n_intern_find_equation;destruct(nStoreFind st w);cbn[fst];
 [exact View|apply n_append_view_mono;exact View].
Qed.
Theorem n_intern_flag hashes st w : nScratchOn(fst(nStoreIntern hashes st w))=nScratchOn st.
Proof. rewrite n_intern_find_equation;destruct(nStoreFind st w);reflexivity. Qed.
Theorem n_intern_count_mono hashes st w :
 (nNodeCount st<=nNodeCount(fst(nStoreIntern hashes st w)))%nat.
Proof.
 rewrite n_intern_find_equation;destruct(nStoreFind st w);cbn[fst];[lia|].
 rewrite n_append_count;lia.
Qed.
Theorem n_intern_derived_old hashes st rank w h : NWFAt hashes st rank -> NLive st h ->
 nStoreDerived(fst(nStoreIntern hashes st w))h=nStoreDerived st h.
Proof.
 intros WF Live;rewrite n_intern_find_equation;destruct(nStoreFind st w);cbn[fst];[reflexivity|].
 apply n_append_derived_old;
 [exact(n_wf_sized_p hashes st rank WF)|exact(n_wf_sized_s hashes st rank WF)|exact Live].
Qed.
Theorem n_intern_der_of_view hashes st rank w v : NWFAt hashes st rank -> NViewOK st v ->
 nStoreDerOfView hashes(fst(nStoreIntern hashes st w))v=nStoreDerOfView hashes st v.
Proof.
 intros WF Valid;apply n_der_of_view_congr;intros c Child.
 exact(n_intern_derived_old hashes st rank w c WF(Valid c Child)).
Qed.
Theorem n_intern_metadata hashes st rank v :
 NWFAt hashes st rank -> NViewOK st v -> NInternCapacity st v ->
 nStoreDerived(fst(nStoreIntern hashes st v))(snd(nStoreIntern hashes st v))=
 nStoreDerOfView hashes st v.
Proof.
 intros WF Valid Cap;destruct(n_intern_wf_view hashes st rank v WF Valid Cap)as[After View].
 rewrite(n_wf_der_exact hashes(fst(nStoreIntern hashes st v))(nInternRank st rank v)After
  (snd(nStoreIntern hashes st v))v View).
 exact(n_intern_der_of_view hashes st rank v v WF Valid).
Qed.

(** A successful finite readback is transferred at precisely the same
    fuel. The separately proved rank theorem, not fuel shortening by
    assumption, then gives the destination's canonical readback. *)
Theorem n_denote_aux_view_mono st st' fuel :
 (forall h v,nStoreView st h=Some v -> nStoreView st' h=Some v) ->
 forall h name,nDenoteAux st fuel h=Some name -> nDenoteAux st' fuel h=Some name.
Proof.
 intro Mono;induction fuel as[|fuel IH];intros h name Read;[discriminate|].
 cbn[nDenoteAux]in Read|-*;destruct(nStoreView st h)as[v|]eqn:View;[|discriminate].
 rewrite(Mono h v View);destruct v as[|p bytes|p number];[exact Read| |];
 destruct(nDenoteAux st fuel p)as[parent|]eqn:Parent;cbn[option_map]in Read;try discriminate;
 rewrite(IH p parent Parent);exact Read.
Qed.
Theorem n_intern_denote_old hashes st rank w h :
 NWFAt hashes st rank -> NViewOK st w -> NInternCapacity st w -> NLive st h ->
 nDenote(fst(nStoreIntern hashes st w))h=nDenote st h.
Proof.
 intros WF Valid Cap Live.
 destruct(n_denote_live st rank h(n_wf_rank hashes st rank WF)Live)as[name Read].
 destruct(n_intern_wf_view hashes st rank w WF Valid Cap)as[After View].
 pose proof(n_denote_aux_view_mono st(fst(nStoreIntern hashes st w))
  (Datatypes.S(nNodeCount st))(n_intern_view_mono hashes st w)h name Read)as Transfer.
 pose proof(n_denote_aux_success_canonical(fst(nStoreIntern hashes st w))(nInternRank st rank w)
  (Datatypes.S(nNodeCount st))h name
  (n_wf_rank hashes(fst(nStoreIntern hashes st w))(nInternRank st rank w)After)Transfer)as Result.
 rewrite Read;exact Result.
Qed.
Theorem n_intern_denote_view hashes st rank w v :
 NWFAt hashes st rank -> NViewOK st w -> NInternCapacity st w -> NViewOK st v ->
 nDenoteView(fst(nStoreIntern hashes st w))v=nDenoteView st v.
Proof.
 intros WF Valid Cap ValidV;destruct v as[|p bytes|p number];cbn[nDenoteView];[reflexivity| |];
 rewrite(n_intern_denote_old hashes st rank w p WF Valid Cap(ValidV p(or_introl eq_refl)));reflexivity.
Qed.
Theorem n_intern_denotation hashes st rank v :
 NWFAt hashes st rank -> NViewOK st v -> NInternCapacity st v ->
 nDenote(fst(nStoreIntern hashes st v))(snd(nStoreIntern hashes st v))=nDenoteView st v.
Proof.
 intros WF Valid Cap;destruct(n_intern_wf_view hashes st rank v WF Valid Cap)as[After View].
 rewrite(n_denote_unfold(fst(nStoreIntern hashes st v))(nInternRank st rank v)
  (snd(nStoreIntern hashes st v))v
  (n_wf_rank hashes(fst(nStoreIntern hashes st v))(nInternRank st rank v)After)View).
 exact(n_intern_denote_view hashes st rank v v WF Valid Cap Valid).
Qed.
Theorem n_intern_denotes hashes st rank v :
 NWFAt hashes st rank -> NViewOK st v -> NInternCapacity st v ->
 exists name,nDenote(fst(nStoreIntern hashes st v))(snd(nStoreIntern hashes st v))=Some name.
Proof.
 intros WF Valid Cap;destruct(n_intern_wf_view hashes st rank v WF Valid Cap)as[After View].
 apply n_denote_live with(rank:=nInternRank st rank v).
 - exact(n_wf_rank hashes(fst(nStoreIntern hashes st v))(nInternRank st rank v)After).
 - exists v;exact View.
Qed.

Theorem n_checked_hit hashes st v h : nStoreFind st v=Some h ->
 nStoreInternChecked hashes st v=Some(h,st).
Proof. intro Hit;unfold nStoreInternChecked;rewrite Hit;reflexivity. Qed.
Theorem n_checked_miss hashes st v : nStoreFind st v=None -> nStoreCapOK st v ->
 nStoreInternChecked hashes st v=Some(nStoreFresh st v,nStoreAppend hashes st v).
Proof.
 intros Miss Cap;unfold nStoreInternChecked;rewrite Miss.
 assert(Room:(Z.of_nat(nTableSizeOf(nSelected st)v)<?nameIndexCap)=true)
  by(apply Z.ltb_lt;exact Cap).
 rewrite Room,n_intern_find_equation,Miss;reflexivity.
Qed.
Theorem n_checked_failure_iff hashes st v : nStoreInternChecked hashes st v=None <->
 nStoreFind st v=None /\ nameIndexCap<=Z.of_nat(nTableSizeOf(nSelected st)v).
Proof.
 unfold nStoreInternChecked;destruct(nStoreFind st v)eqn:Find.
 - split;[discriminate|intros[Bad _];discriminate].
 - rewrite n_intern_find_equation,Find.
   destruct(Z.of_nat(nTableSizeOf(nSelected st)v)<?nameIndexCap)eqn:Room.
   + apply Z.ltb_lt in Room;split;[discriminate|intros[_ Full];lia].
   + apply Z.ltb_ge in Room;split;[intros _;split;[reflexivity|exact Room]|intros _;reflexivity].
Qed.
Theorem n_checked_result hashes st v h st' : nStoreInternChecked hashes st v=Some(h,st') ->
 nStoreIntern hashes st v=(st',h) /\ NInternCapacity st v.
Proof.
 unfold nStoreInternChecked;destruct(nStoreFind st v)as[found|]eqn:Find.
 - intro Run;injection Run as Same State;subst found st';split.
   + rewrite n_intern_find_equation,Find;reflexivity.
   + intro Miss;rewrite Find in Miss;discriminate.
 - destruct(Z.of_nat(nTableSizeOf(nSelected st)v)<?nameIndexCap)eqn:Room;[|discriminate].
   destruct(nStoreIntern hashes st v)as[after returned]eqn:Intern;intro Run.
   injection Run as Same State;subst returned after;split;[reflexivity|].
   intros _;apply Z.ltb_lt in Room;exact Room.
Qed.
Theorem n_checked_spec hashes st rank v h st' :
 NWFAt hashes st rank -> NViewOK st v -> nStoreInternChecked hashes st v=Some(h,st') ->
 NWFAt hashes st'(nInternRank st rank v) /\ nStoreView st' h=Some v /\
 nStoreDerived st' h=nStoreDerOfView hashes st v /\
 nDenote st' h=nDenoteView st v /\ (exists name,nDenote st' h=Some name) /\
 (forall i u,nStoreView st i=Some u -> nStoreView st' i=Some u) /\
 (forall i,NLive st i -> nDenote st' i=nDenote st i) /\ nScratchOn st'=nScratchOn st.
Proof.
 intros WF Valid Run;destruct(n_checked_result hashes st v h st' Run)as[Intern Cap].
 pose proof(n_intern_wf_view hashes st rank v WF Valid Cap)as[After View].
 pose proof(n_intern_metadata hashes st rank v WF Valid Cap)as Der.
 pose proof(n_intern_denotation hashes st rank v WF Valid Cap)as Denote.
 pose proof(n_intern_denotes hashes st rank v WF Valid Cap)as Total.
 pose proof(n_intern_view_mono hashes st v)as Mono.
 pose proof(n_intern_denote_old hashes st rank v)as Old.
 pose proof(n_intern_flag hashes st v)as Flag.
 rewrite Intern in After,View,Der,Denote,Total,Mono,Old,Flag;cbn[fst snd]in *.
 split;[exact After|split;[exact View|split;[exact Der|split;[exact Denote|]]]].
 split;[exact Total|split;[exact Mono|split;[|exact Flag]]].
 intros i Live;exact(Old i WF Valid Cap Live).
Qed.

End AguaLArenaTypedNameIntern.
Print Assumptions AguaLArenaTypedNameIntern.n_intern_wf_view.
Print Assumptions AguaLArenaTypedNameIntern.n_intern_metadata.
Print Assumptions AguaLArenaTypedNameIntern.n_intern_denotation.
Print Assumptions AguaLArenaTypedNameIntern.n_checked_failure_iff.
Print Assumptions AguaLArenaTypedNameIntern.n_checked_spec.
