(** Discharge the pi_nstr code premises on all 1,819 declarations of the
    generated checker program. Successful finite execution, the persistent
    parent and the input invariants remain explicit. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaHandle
  AguaLArenaNameStores AguaLArenaNameStringSlices AguaLArenaPool
  AguaLTypedNameStringQuery AguaLArenaTypedNameProjection
  AguaLArenaTypedNameRank AguaLArenaTypedNamePromotionWF
  AguaLArenaPersistentStringPromotion AguaCheckerSourceProgram
  AguaCheckerSourcePart040 AguaCheckerSourcePart041
  AguaCheckerStringRead AguaCheckerStringFind AguaCheckerStringPush AguaCheckerStringIntern.
Import ListNotations X64Words AguaL AguaLArenaHandle
  AguaLArenaNameStores AguaLArenaNameStringSlices AguaLArenaPool
  AguaLTypedNameStringQuery AguaLArenaTypedNameProjection
  AguaLArenaTypedNameRank AguaLArenaTypedNamePromotionWF
  AguaLArenaPersistentStringPromotion.
Open Scope string_scope.
Unset Implicit Arguments.
Module AguaLCheckerPersistentString.

Lemma checker_pi_nstr :
  lookup AguaCheckerSourceProgram "pi_nstr" = Some AguaCheckerSourceFn1282.
Proof. vm_compute; reflexivity. Qed.
Lemma checker_pool_copy0 :
  lookup AguaCheckerSourceProgram "pool_copy0" = Some AguaCheckerSourceFn1314.
Proof. vm_compute; reflexivity. Qed.
Lemma checker_pool_alloc0 :
  lookup AguaCheckerSourceProgram "pool_alloc0" = Some AguaCheckerSourceFn1312.
Proof. vm_compute; reflexivity. Qed.

Local Opaque AguaCheckerSourceProgram.
Theorem checker_pi_nstr_success hashes st rank parent payload totalFuel
  state offset length returned final :
  NPromotionWFAt hashes st rank -> NLive st parent -> persistent parent = true ->
  NameStores (nStoreGraph st) (heap state) -> NameStringSlices (heap state) ->
  PoolOK (heap state) -> StringQuery (heap state) offset length payload ->
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram totalFuel)
    "pi_nstr" [encode parent;offset;length] state = Ok (returned,final) ->
  exists h ns fuel ready saved offAfter interAfter,
    PersistentStringPromotion hashes st rank AguaCheckerSourceProgram totalFuel
      state parent offset length payload returned final h ns fuel ready saved offAfter interAfter.
Proof.
  intros WF Live Persistent Stores Slices Pool Query Run.
  exact (pi_nstr_persistent_success hashes st rank parent payload
    AguaCheckerSourceProgram totalFuel state offset length returned final
    WF Live Persistent Stores Slices Pool Query
    checker_pi_nstr checker_pool_copy0 checker_pool_alloc0 ltac:(split; reflexivity)
    checker_lit_hash_lookup checker_limbs_eq_lookup checker_nstr_match_lookup
    checker_nstr_find_lookup checker_nstr_push_lookup checker_intern_nstr_lookup Run).
Qed.
End AguaLCheckerPersistentString.
Print Assumptions AguaLCheckerPersistentString.checker_pi_nstr_success.
