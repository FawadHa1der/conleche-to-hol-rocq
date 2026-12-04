(** Source-only F4: semantic memo adequacy is an independent INITIAL
    invariant, stronger than upstream bounded persistent-value PMemoR.
    Ordinary map update requires a sound entry in the current typed store;
    it is not a recursive-execution or guessed-final-state premise. Old-live
    canonical transport follows the actual persistent append/check equations. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith.
From ConLeche Require Import X64Words AguaLArenaHandle AguaLArenaTypedNameLevelStore
 AguaLArenaTypedNameProjection AguaLArenaTypedNameDenotation AguaLArenaTypedNameRank
 AguaLArenaTypedNameOperations AguaLArenaTypedNamePersistentOps
 AguaLArenaTypedNamePersistentDenotation AguaLArenaNamePromotionMemoCodec.
Import ListNotations X64Words AguaLArenaHandle AguaLArenaTypedNameLevelStore
 AguaLArenaTypedNameProjection AguaLArenaTypedNameDenotation AguaLArenaTypedNameRank
 AguaLArenaTypedNameOperations AguaLArenaTypedNamePersistentOps
 AguaLArenaTypedNamePersistentDenotation AguaLArenaNamePromotionMemoCodec.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaNamePromotionMemoSound.

Definition NamePromotionMemoEntry st key result : Prop :=
 NLive st key /\ NLive st result /\ persistent result=true /\ nDenote st result=nDenote st key.
Definition NamePromotionMemoSound st (memo:NamePromotionMemo) : Prop :=
 forall key result,memo key=Some result -> NamePromotionMemoEntry st key result.

Theorem name_memo_sound_empty st : NamePromotionMemoSound st namePromotionMemoEmpty.
Proof. intros key result Hit;discriminate Hit. Qed.
Theorem name_memo_sound_hit st memo key result :
 NamePromotionMemoSound st memo -> memo key=Some result ->
 NLive st key /\ NLive st result /\ persistent result=true /\ nDenote st result=nDenote st key.
Proof. intros Sound Hit;exact(Sound key result Hit). Qed.
Theorem name_memo_entry_identity st key : NLive st key -> persistent key=true ->
 NamePromotionMemoEntry st key key.
Proof. intros Live Persistent;split;[exact Live|split;[exact Live|split;[exact Persistent|reflexivity]]]. Qed.
Theorem name_memo_sound_bind st memo key result :
 NamePromotionMemoSound st memo -> NamePromotionMemoEntry st key result ->
 NamePromotionMemoSound st(namePromotionMemoBind memo key result).
Proof.
 intros Sound Entry other value Hit;unfold namePromotionMemoBind in Hit.
 destruct(nParentEq other key)eqn:Same.
 - apply n_parent_eq_law in Same;subst other;injection Hit as Value;subst value;exact Entry.
 - exact(Sound other value Hit).
Qed.
Theorem name_memo_entry_append hashes st rank view key result :
 NRankAt st rank -> NamePromotionMemoEntry st key result ->
 NamePromotionMemoEntry(nPersistentAppend hashes st view)key result.
Proof.
 intros Ranked[KeyLive[ResultLive[Persistent Meaning]]].
 split;[apply n_persistent_append_live_mono;exact KeyLive|].
 split;[apply n_persistent_append_live_mono;exact ResultLive|split;[exact Persistent|]].
 rewrite(n_persistent_append_denote_old hashes st rank view result Ranked ResultLive),
  (n_persistent_append_denote_old hashes st rank view key Ranked KeyLive);exact Meaning.
Qed.
Theorem name_memo_sound_append hashes st rank view memo :
 NRankAt st rank -> NamePromotionMemoSound st memo ->
 NamePromotionMemoSound(nPersistentAppend hashes st view)memo.
Proof.
 intros Ranked Sound key result Hit;apply(name_memo_entry_append hashes st rank view key result Ranked).
 exact(Sound key result Hit).
Qed.
Theorem name_memo_sound_checked hashes st rank view returned after memo :
 NRankAt st rank -> NamePromotionMemoSound st memo ->
 nPersistentInternChecked hashes st view=Some(returned,after) ->
 NamePromotionMemoSound after memo.
Proof.
 intros Ranked Sound Checked;unfold nPersistentInternChecked in Checked.
 destruct(nTableFind(nPers st)view)as[found|]eqn:Find.
 - injection Checked as Handle Store;subst after;exact Sound.
 - destruct(Z.of_nat(nTableSizeOf(nPers st)view)<?nameIndexCap);[|discriminate].
   injection Checked as Handle Store;subst after.
   exact(name_memo_sound_append hashes st rank view memo Ranked Sound).
Qed.
Theorem name_memo_sound_pointwise st before after :
 (forall key,before key=after key) -> NamePromotionMemoSound st before -> NamePromotionMemoSound st after.
Proof. intros Equal Sound key result Hit;apply Sound;rewrite Equal;exact Hit. Qed.

End AguaLArenaNamePromotionMemoSound.
Print Assumptions AguaLArenaNamePromotionMemoSound.name_memo_sound_empty.
Print Assumptions AguaLArenaNamePromotionMemoSound.name_memo_sound_hit.
Print Assumptions AguaLArenaNamePromotionMemoSound.name_memo_entry_identity.
Print Assumptions AguaLArenaNamePromotionMemoSound.name_memo_sound_bind.
Print Assumptions AguaLArenaNamePromotionMemoSound.name_memo_entry_append.
Print Assumptions AguaLArenaNamePromotionMemoSound.name_memo_sound_append.
Print Assumptions AguaLArenaNamePromotionMemoSound.name_memo_sound_checked.
Print Assumptions AguaLArenaNamePromotionMemoSound.name_memo_sound_pointwise.
