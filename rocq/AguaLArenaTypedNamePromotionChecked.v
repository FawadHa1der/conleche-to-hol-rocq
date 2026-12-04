(** F6 source-only name-component computation following promoteN's order.
    Zero fuel fails before persistence; scratch memo hits precede view reads.
    A miss recursively promotes the parent only for string/number nodes,
    checks persistent interning, then overrides the original key in the
    returned memo. Anonymous consumes no child fuel. No physical execution,
    totality, exact error identity or whole AM/four-store refinement is claimed. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import AguaLArenaHandle AguaLArenaTypedNameLevelStore
 AguaLArenaTypedNameOperations AguaLArenaTypedNamePersistentOps
 AguaLArenaNamePromotionMemoCodec.
Import ListNotations AguaLArenaHandle AguaLArenaTypedNameLevelStore
 AguaLArenaTypedNameOperations AguaLArenaTypedNamePersistentOps
 AguaLArenaNamePromotionMemoCodec.
Unset Implicit Arguments.
Module AguaLArenaTypedNamePromotionChecked.

Definition nPromoteFinish hashes memo st original view
 : option(NamePromotionMemo*handle NameKind*NStore) :=
 match nPersistentInternChecked hashes st view with
 |Some(result,after)=>Some(namePromotionMemoBind memo original result,result,after)
 |None=>None end.

Fixpoint nPromoteChecked (hashes:NameHashPrimitives)(fuel:nat)
 (memo:NamePromotionMemo)(st:NStore)(h:handle NameKind)
 : option(NamePromotionMemo*handle NameKind*NStore) :=
 match fuel with
 |O=>None
 |Datatypes.S rest=>
  if persistent h then Some(memo,h,st) else
  match memo h with
  |Some result=>Some(memo,result,st)
  |None=>match nStoreView st h with
   |None=>None
   |Some NAnonymous=>nPromoteFinish hashes memo st h NAnonymous
   |Some(NString parent payload)=>
    match nPromoteChecked hashes rest memo st parent with
    |Some(nextMemo,promoted,middle)=>nPromoteFinish hashes nextMemo middle h(NString promoted payload)
    |None=>None end
   |Some(NNumber parent number)=>
    match nPromoteChecked hashes rest memo st parent with
    |Some(nextMemo,promoted,middle)=>nPromoteFinish hashes nextMemo middle h(NNumber promoted number)
    |None=>None end
   end
  end
 end.

Theorem n_promote_zero hashes memo st h : nPromoteChecked hashes O memo st h=None.
Proof. reflexivity. Qed.
Theorem n_promote_persistent hashes fuel memo st h : persistent h=true ->
 nPromoteChecked hashes(Datatypes.S fuel)memo st h=Some(memo,h,st).
Proof. intro Persistent;cbn[nPromoteChecked];rewrite Persistent;reflexivity. Qed.
Theorem n_promote_memo_hit hashes fuel memo st h result : persistent h=false -> memo h=Some result ->
 nPromoteChecked hashes(Datatypes.S fuel)memo st h=Some(memo,result,st).
Proof. intros Scratch Hit;cbn[nPromoteChecked];rewrite Scratch,Hit;reflexivity. Qed.

Theorem n_promote_anon_zero_remaining hashes memo st h :
 persistent h=false -> memo h=None -> nStoreView st h=Some NAnonymous ->
 nPromoteChecked hashes(Datatypes.S O)memo st h=nPromoteFinish hashes memo st h NAnonymous.
Proof. intros Scratch Miss View;cbn[nPromoteChecked];rewrite Scratch,Miss,View;reflexivity. Qed.

Theorem n_promote_string_miss hashes fuel memo st h parent payload :
 persistent h=false -> memo h=None -> nStoreView st h=Some(NString parent payload) ->
 nPromoteChecked hashes(Datatypes.S fuel)memo st h=
 match nPromoteChecked hashes fuel memo st parent with
 |Some(nextMemo,promoted,middle)=>nPromoteFinish hashes nextMemo middle h(NString promoted payload)
 |None=>None end.
Proof. intros Scratch Miss View;cbn[nPromoteChecked];rewrite Scratch,Miss,View;reflexivity. Qed.

Theorem n_promote_number_miss hashes fuel memo st h parent number :
 persistent h=false -> memo h=None -> nStoreView st h=Some(NNumber parent number) ->
 nPromoteChecked hashes(Datatypes.S fuel)memo st h=
 match nPromoteChecked hashes fuel memo st parent with
 |Some(nextMemo,promoted,middle)=>nPromoteFinish hashes nextMemo middle h(NNumber promoted number)
 |None=>None end.
Proof. intros Scratch Miss View;cbn[nPromoteChecked];rewrite Scratch,Miss,View;reflexivity. Qed.

Theorem n_promote_finish_success hashes memo st original view nextMemo result after :
 nPromoteFinish hashes memo st original view=Some(nextMemo,result,after) ->
 nPersistentInternChecked hashes st view=Some(result,after) /\
 nextMemo=namePromotionMemoBind memo original result.
Proof.
 unfold nPromoteFinish;destruct(nPersistentInternChecked hashes st view)as[[fresh store]|]eqn:Checked;
 [|discriminate].
 intro Run;injection Run as Memo Handle Store;subst nextMemo result after;split;[rewrite ?Checked;reflexivity|reflexivity].
Qed.

Theorem n_promote_finish_bind_here hashes memo st original view nextMemo result after :
 nPromoteFinish hashes memo st original view=Some(nextMemo,result,after) -> nextMemo original=Some result.
Proof.
 intro Run;destruct(n_promote_finish_success hashes memo st original view nextMemo result after Run)as[Checked Memo].
 rewrite Memo;apply name_memo_bind_here.
Qed.

End AguaLArenaTypedNamePromotionChecked.
Print Assumptions AguaLArenaTypedNamePromotionChecked.n_promote_zero.
Print Assumptions AguaLArenaTypedNamePromotionChecked.n_promote_persistent.
Print Assumptions AguaLArenaTypedNamePromotionChecked.n_promote_memo_hit.
Print Assumptions AguaLArenaTypedNamePromotionChecked.n_promote_anon_zero_remaining.
Print Assumptions AguaLArenaTypedNamePromotionChecked.n_promote_string_miss.
Print Assumptions AguaLArenaTypedNamePromotionChecked.n_promote_number_miss.
Print Assumptions AguaLArenaTypedNamePromotionChecked.n_promote_finish_success.
Print Assumptions AguaLArenaTypedNamePromotionChecked.n_promote_finish_bind_here.
