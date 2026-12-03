(** Full pinned LsWF preservation for the EXISTING lsStoreIntern and
    lsStoreInternChecked. LsViewOK is exactly upstream's structural child
    liveness precondition; persistent-child lifetime follows from sync and
    the actual closed LStore view. Nested full LStoreWF, including its full
    NStoreWF and the same nameMixHash, is preserved literally.

    Returned canonical meaning follows from the derived actual view. No
    arbitrary cons-hit correctness, hash equality, successful readback or
    shortened fuel is supplied as an invariant or interning premise. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith.
From ConLeche Require Import Syntax X64Words AguaLArenaHandle AguaLArenaTable
 AguaLArenaUniverseListKeys AguaLArenaUniverseListTables AguaLArenaTypedNameLevelStore
 AguaLArenaTypedNameOperations AguaLArenaTypedLevelRank AguaLArenaTypedLevelWF
 AguaLArenaTypedLsStore AguaLArenaTypedLsDenotation AguaLArenaTypedLsRank
 AguaLArenaTypedLsWF AguaLArenaTypedLsInternWFTables.
Import ListNotations X64Words AguaLArenaHandle AguaLArenaTable AguaLArenaUniverseListKeys
 AguaLArenaUniverseListTables AguaLArenaTypedNameLevelStore AguaLArenaTypedNameOperations
 AguaLArenaTypedLevelRank AguaLArenaTypedLevelWF AguaLArenaTypedLsStore
 AguaLArenaTypedLsDenotation AguaLArenaTypedLsRank AguaLArenaTypedLsWF AguaLArenaTypedLsInternWFTables.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaTypedLsInternWF.

Definition LsViewOK (st:LsStore) (key:LsNodeView) : Prop :=
 forall c,In c key -> LLive(lsLevels st)c.
Definition LsInternCapacity (st:LsStore) (key:LsNodeView) : Prop :=
 lsStoreFind st key=None -> lsStoreCapOK st key.

Lemma lsi_closed_child_persistent hashes st c : LsWF hashes st -> lsScratchOn st=false ->
 LLive(lsLevels st)c -> persistent c=true.
Proof.
 intros WF Off[v View].
 assert(LevelOff:lScratchOn(lsLevels st)=false)by(rewrite <-(ls_wf_sync hashes st WF);exact Off).
 unfold lStoreView in View;destruct(persistent c)eqn:Pers;[reflexivity|].
 rewrite LevelOff in View;discriminate.
Qed.

Theorem lsi_append_wf hashes st key : LsWF hashes st -> LsViewOK st key -> lsStoreCapOK st key ->
 lsTableFind(lsPers st)key=None -> lsTableFind(lsScr st)key=None ->
 LsWF hashes(lsiAppend(nameMixHash hashes)st key).
Proof.
 intros WF Valid Cap MissP MissS.
 set(after:=lsiAppend(nameMixHash hashes)st key).
 set(fresh:=lsiFresh st).
 assert(NewView:lsStoreView after fresh=Some key)by(apply lsi_append_new_view;exact Cap).
 assert(NewPers:persistent fresh=negb(lsScratchOn st))by(apply lsi_fresh_pers with(key:=key);exact Cap).
 assert(Mono:forall h v,lsStoreView st h=Some v -> lsStoreView after h=Some v).
 { intros h v View;apply lsi_append_mono;exact View. }
 assert(Inv:forall h v,lsStoreView after h=Some v -> lsStoreView st h=Some v \/ (h=fresh /\ v=key)).
 { intros h v View;apply(lsi_append_inv(nameMixHash hashes)st key h v);[exact Cap|exact View]. }
 assert(FindP:forall v,lsTableFind(lsPers after)v=
  if lsScratchOn st then lsTableFind(lsPers st)v else
  if levelListEq v key then Some fresh else lsTableFind(lsPers st)v).
 { intro v;apply lsi_append_find_p. }
 assert(FindS:forall v,lsTableFind(lsScr after)v=
  if lsScratchOn st then
   if levelListEq v key then Some fresh else lsTableFind(lsScr st)v
  else lsTableFind(lsScr st)v).
 { intro v;apply lsi_append_find_s. }
 assert(DerView:forall v,lsDerOfView(nameMixHash hashes)after v=lsDerOfView(nameMixHash hashes)st v).
 { intro v;apply lsi_append_der_view. }
 constructor.
 - exact(ls_wf_levels hashes st WF).
 - intros h v View c Child;destruct(Inv h v View)as[Old|[Same SameV]].
   + exact(ls_wf_children hashes st WF h v Old c Child).
   + subst h v;pose proof(Valid c Child)as Live;split;[exact Live|].
     intro Pers;rewrite NewPers in Pers;destruct(lsScratchOn st)eqn:On;[discriminate|].
     exact(lsi_closed_child_persistent hashes st c WF On Live).
 - intros v h;rewrite FindP;destruct(lsScratchOn st)eqn:On.
   + split.
     * intro Hit;destruct(proj1(ls_wf_cons_p hashes st WF v h)Hit)as[View Pers].
       split;[apply Mono;exact View|exact Pers].
     * intros[View Pers];destruct(Inv h v View)as[Old|[Same SameV]].
       -- apply(proj2(ls_wf_cons_p hashes st WF v h));split;assumption.
       -- subst h;rewrite NewPers in Pers;rewrite ?On in Pers;discriminate.
   + split.
     * destruct(levelListEq v key)eqn:Eq;intro Hit.
       -- apply level_list_eq_law in Eq;subst v;injection Hit as Same;subst h.
          split;[exact NewView|rewrite NewPers;rewrite ?On;reflexivity].
       -- destruct(proj1(ls_wf_cons_p hashes st WF v h)Hit)as[View Pers].
          split;[apply Mono;exact View|exact Pers].
     * intros[View Pers];destruct(Inv h v View)as[Old|[Same SameV]].
       -- pose proof(proj2(ls_wf_cons_p hashes st WF v h)(conj Old Pers))as Hit.
          destruct(levelListEq v key)eqn:Eq;[|exact Hit].
          apply level_list_eq_law in Eq;subst v;rewrite MissP in Hit;discriminate.
       -- subst h v;rewrite(eqb_refl level_list_eq_law key);reflexivity.
 - intros v h;rewrite FindS;destruct(lsScratchOn st)eqn:On.
   + split.
     * destruct(levelListEq v key)eqn:Eq;intro Hit.
       -- apply level_list_eq_law in Eq;subst v;injection Hit as Same;subst h.
          split;[exact NewView|rewrite NewPers;rewrite ?On;reflexivity].
       -- destruct(proj1(ls_wf_cons_s hashes st WF v h)Hit)as[View Scr].
          split;[apply Mono;exact View|exact Scr].
     * intros[View Scr];destruct(Inv h v View)as[Old|[Same SameV]].
       -- pose proof(proj2(ls_wf_cons_s hashes st WF v h)(conj Old Scr))as Hit.
          destruct(levelListEq v key)eqn:Eq;[|exact Hit].
          apply level_list_eq_law in Eq;subst v;rewrite MissS in Hit;discriminate.
       -- subst h v;rewrite(eqb_refl level_list_eq_law key);reflexivity.
   + split.
     * intro Hit;destruct(proj1(ls_wf_cons_s hashes st WF v h)Hit)as[View Scr].
       split;[apply Mono;exact View|exact Scr].
     * intros[View Scr];destruct(Inv h v View)as[Old|[Same SameV]].
       -- apply(proj2(ls_wf_cons_s hashes st WF v h));split;assumption.
       -- subst h;rewrite NewPers in Scr;rewrite ?On in Scr;discriminate.
 - intros v h;rewrite FindS,FindP;destruct(lsScratchOn st)eqn:On.
   + destruct(levelListEq v key)eqn:Eq;intro Hit.
     * apply level_list_eq_law in Eq;subst v;exact MissP.
     * exact(ls_wf_fresh hashes st WF v h Hit).
   + intro Hit;rewrite(ls_wf_scratch_off hashes st WF On),ls_table_find_empty in Hit;discriminate.
 - intros h v View;rewrite DerView;destruct(Inv h v View)as[Old|[Same SameV]].
   + unfold after;rewrite(lsi_append_derived_old(nameMixHash hashes)st key h v
      (ls_wf_sized_p hashes st WF)(ls_wf_sized_s hashes st WF)Old).
     exact(ls_wf_der_exact hashes st WF h v Old).
   + subst h v;apply lsi_append_derived_new;
     [exact(ls_wf_sized_p hashes st WF)|exact(ls_wf_sized_s hashes st WF)|exact Cap].
 - unfold after;cbn[lsiAppend withLsTables lsPers];destruct(lsScratchOn st);
   [exact(ls_wf_sized_p hashes st WF)|apply lsi_table_sized_push;exact(ls_wf_sized_p hashes st WF)].
 - unfold after;cbn[lsiAppend withLsTables lsScr];destruct(lsScratchOn st);
   [apply lsi_table_sized_push;exact(ls_wf_sized_s hashes st WF)|exact(ls_wf_sized_s hashes st WF)].
 - unfold after;cbn[lsiAppend withLsTables lsPers];unfold lsStoreCapOK,lsTableSizeOf in Cap.
   destruct(lsScratchOn st);[exact(ls_wf_cap_p hashes st WF)|apply lsi_table_cap_push;exact Cap].
 - unfold after;cbn[lsiAppend withLsTables lsScr];unfold lsStoreCapOK,lsTableSizeOf in Cap.
   destruct(lsScratchOn st);[apply lsi_table_cap_push;exact Cap|exact(ls_wf_cap_s hashes st WF)].
 - intro Off;change(lsScratchOn st=false)in Off;unfold after;cbn[lsiAppend withLsTables lsScr].
   rewrite Off;exact(ls_wf_scratch_off hashes st WF Off).
 - exact(ls_wf_sync hashes st WF).
Qed.

Lemma lsi_miss_tables hashes st key : LsWF hashes st -> lsStoreFind st key=None ->
 lsTableFind(lsPers st)key=None /\ lsTableFind(lsScr st)key=None.
Proof.
 intros WF Miss;unfold lsStoreFind in Miss.
 change(match lsTableFind(lsPers st)key with Some h=>Some h|
  None=>if lsScratchOn st then lsTableFind(lsScr st)key else None end=None)in Miss.
 destruct(lsTableFind(lsPers st)key)eqn:P;[discriminate|split;[reflexivity|]].
 destruct(lsScratchOn st)eqn:On;[exact Miss|].
 rewrite(ls_wf_scratch_off hashes st WF On);apply ls_table_find_empty.
Qed.
Theorem lsi_intern_wf_view hashes st key : LsWF hashes st -> LsViewOK st key -> LsInternCapacity st key ->
 LsWF hashes(fst(lsStoreIntern(nameMixHash hashes)st key)) /\
 lsStoreView(fst(lsStoreIntern(nameMixHash hashes)st key))(snd(lsStoreIntern(nameMixHash hashes)st key))=Some key.
Proof.
 intros WF Valid Capacity;rewrite lsi_intern_find;destruct(lsStoreFind st key)as[h|]eqn:Find;cbn[fst snd].
 - split;[exact WF|exact(ls_wf_find_view hashes st key h WF Find)].
 - pose proof(Capacity Find)as Cap;destruct(lsi_miss_tables hashes st key WF Find)as[P S];split.
   + exact(lsi_append_wf hashes st key WF Valid Cap P S).
   + exact(lsi_append_new_view(nameMixHash hashes)st key Cap).
Qed.

Theorem lsi_checked_result mixHash st key h st' : lsStoreInternChecked mixHash st key=Some(h,st') ->
 lsStoreIntern mixHash st key=(st',h) /\ LsInternCapacity st key.
Proof.
 unfold lsStoreInternChecked;destruct(lsStoreFind st key)as[found|]eqn:Find.
 - intro Run;injection Run as Same State;subst found st';split.
   + rewrite lsi_intern_find,Find;reflexivity.
   + intro Miss;rewrite Find in Miss;discriminate.
 - change((if Z.of_nat(List.length(nodes(if lsScratchOn st then lsScr st else lsPers st)))<?67108864
    then let '(after,returned):=lsStoreIntern mixHash st key in Some(returned,after)
    else None)=Some(h,st') ->
    lsStoreIntern mixHash st key=(st',h) /\ LsInternCapacity st key).
   destruct(Z.of_nat(List.length(nodes(if lsScratchOn st then lsScr st else lsPers st)))<?67108864)
    eqn:Room;[|discriminate].
   destruct(lsStoreIntern mixHash st key)as[after returned]eqn:Intern;intro Run.
   injection Run as Same State;subst returned after;split;[reflexivity|].
   intros _;apply Z.ltb_lt in Room;exact Room.
Qed.

Theorem lsi_checked_spec hashes st key h st' :
 LsWF hashes st -> LsViewOK st key -> lsStoreInternChecked(nameMixHash hashes)st key=Some(h,st') ->
 LsWF hashes st' /\ lsStoreView st' h=Some key /\
 lsStoreDerived st' h=lsDerOfView(nameMixHash hashes)st key /\
 lsDenote st' h=lDenoteList(lsLevels st)key /\ (exists values,lsDenote st' h=Some values) /\
 (forall i value,lsStoreView st i=Some value -> lsStoreView st' i=Some value) /\
 (forall i,LsLive st i -> lsDenote st' i=lsDenote st i) /\
 lsLevels st'=lsLevels st /\ lsScratchOn st'=lsScratchOn st.
Proof.
 intros WF Valid Run;destruct(lsi_checked_result(nameMixHash hashes)st key h st' Run)as[Intern Cap].
 destruct(lsi_intern_wf_view hashes st key WF Valid Cap)as[After View].
 rewrite Intern in After,View;cbn[fst snd]in After,View.
 destruct(ls_store_intern_checked_preserves_levels(nameMixHash hashes)st key h st' Run)as[Levels On].
 split;[exact After|split;[exact View|split]].
 - rewrite(ls_wf_der_exact hashes st' After h key View).
   apply ls_der_of_view_only_levels;exact Levels.
 - split;[rewrite(ls_denote_view st' h key View),Levels;reflexivity|split].
   + exact(ls_wf_denote_live hashes st' h After(ex_intro _ key View)).
   + split.
     * intros i value Old;exact(ls_store_intern_checked_preserves_view(nameMixHash hashes)st key h st' i value Run Old).
     * split;[|split;assumption].
       intros i[value Old];unfold lsDenote;rewrite Old,
        (ls_store_intern_checked_preserves_view(nameMixHash hashes)st key h st' i value Run Old),Levels;reflexivity.
Qed.

Theorem lsi_checked_wf hashes st key h st' :
 LsWF hashes st -> LsViewOK st key -> lsStoreInternChecked(nameMixHash hashes)st key=Some(h,st') ->
 LsWF hashes st'.
Proof. intros WF Valid Run;exact(proj1(lsi_checked_spec hashes st key h st' WF Valid Run)). Qed.

End AguaLArenaTypedLsInternWF.
Print Assumptions AguaLArenaTypedLsInternWF.lsi_append_wf.
Print Assumptions AguaLArenaTypedLsInternWF.lsi_intern_wf_view.
Print Assumptions AguaLArenaTypedLsInternWF.lsi_checked_spec.
