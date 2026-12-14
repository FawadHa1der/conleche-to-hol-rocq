(** Actual generated program specialization of name promotion followed by
    scratch_reset(0). All 21 function bindings, both handle base pairs and
    reset code follow from the program. The starting PNContext, liveness
    and two successful executions are still required. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaHandle
  AguaLArenaNameStores AguaLArenaNameMemorySyntax AguaLArenaNameStringSlices AguaLArenaPool
  AguaLArenaTypedNameLevelStore AguaLArenaTypedNameProjection AguaLArenaTypedNameDenotation
  AguaLArenaTypedNameRank
  AguaLArenaTypedNamePromotionWF AguaLArenaTypedNameStringBytes
  AguaLArenaTypedNamePromotionExtension AguaLArenaTypedNamePromotionChecked
  AguaLArenaTypedNamePromotionSuccess AguaLArenaNamePromotionActualContext
  AguaLArenaNamePromotionActualPost AguaLArenaNamePromotionActualCorollaries
  AguaLArenaScratchResetCode AguaLArenaScratchResetTyped.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaHandle
  AguaLArenaNameStores AguaLArenaNameMemorySyntax AguaLArenaNameStringSlices AguaLArenaPool
  AguaLArenaTypedNameLevelStore AguaLArenaTypedNameProjection AguaLArenaTypedNameDenotation
  AguaLArenaTypedNameRank
  AguaLArenaTypedNamePromotionWF AguaLArenaTypedNameStringBytes
  AguaLArenaTypedNamePromotionExtension AguaLArenaTypedNamePromotionChecked
  AguaLArenaTypedNamePromotionSuccess AguaLArenaNamePromotionActualContext
  AguaLArenaNamePromotionActualPost AguaLArenaNamePromotionActualCorollaries
  AguaLArenaScratchResetCode AguaLArenaScratchResetTyped.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
From ConLeche Require Import AguaLArenaNamePromotionReset AguaLCheckerPersistentString
  AguaCheckerSourceProgram AguaCheckerStringRead AguaCheckerStringFind
  AguaCheckerStringPush AguaCheckerStringIntern
  AguaCheckerNumberFind AguaCheckerNumberPush AguaCheckerNumberIntern
  AguaCheckerNullaryFind AguaCheckerNullaryPush AguaCheckerNullaryIntern.
Import AguaLArenaNamePromotionReset AguaLCheckerPersistentString.
Module AguaLCheckerNamePromotionReset.

Lemma checker_promotion_code : PNCode AguaCheckerSourceProgram checker_nanon_push_growth.
Proof.
  constructor.
  - vm_compute; reflexivity.
  - vm_compute; reflexivity.
  - vm_compute; reflexivity.
  - vm_compute; reflexivity.
  - vm_compute; reflexivity.
  - vm_compute; reflexivity.
  - exact checker_pi_nstr.
  - exact checker_pool_copy0.
  - exact checker_pool_alloc0.
  - exact checker_nanon_find_lookup.
  - exact checker_nanon_push_lookup.
  - exact checker_intern_nanon_lookup.
  - exact checker_nnum_find_lookup.
  - exact checker_nnum_push_lookup.
  - exact checker_intern_nnum_lookup.
  - exact checker_lit_hash_lookup.
  - exact checker_limbs_eq_lookup.
  - exact checker_nstr_match_lookup.
  - exact checker_nstr_find_lookup.
  - exact checker_nstr_push_lookup.
  - exact checker_intern_nstr_lookup.
  - split; reflexivity.
  - split; reflexivity.
Qed.

Lemma checker_reset_code :
  lookup AguaCheckerSourceProgram "scratch_reset" = Some exactScratchReset.
Proof. vm_compute; reflexivity. Qed.

Local Opaque AguaCheckerSourceProgram.
Theorem checker_promote_then_reset promotionFuel resetFuel hashes st rank memo h f
  state promotionValues middle resetValues final :
  PNContext hashes st rank memo (heap state) -> NLive st h ->
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram promotionFuel)
    "promote_n" [f;encode h] state = Ok (promotionValues,middle) ->
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram resetFuel)
    "scratch_reset" [W 0] middle = Ok (resetValues,final) ->
  exists nextMemo result after afterRank,
  nPromoteChecked hashes(Z.to_nat(U f))memo st h=Some(nextMemo,result,after) /\
  PNActualPost hashes st rank h state promotionValues middle nextMemo result after afterRank /\
  ScratchResetTypedPost hashes after afterRank middle final /\
  persistent result=true /\
  (exists name,nDenote st h=Some name /\ nDenote(nDropScratch after)result=Some name /\
    denoteMemorySyntaxName(heap state)(Datatypes.S(nNodeCount st))(encode h)=Some name /\
    denoteMemorySyntaxName(heap final)(Datatypes.S(nNodeCount(nDropScratch after)))(encode result)=Some name) /\
  (forall old,NLive st old -> persistent old=true ->
    nDenote(nDropScratch after)old=nDenote st old /\
    denoteMemorySyntaxName(heap final)(Datatypes.S(nNodeCount(nDropScratch after)))(encode old)=
    denoteMemorySyntaxName(heap state)(Datatypes.S(nNodeCount st))(encode old)).
Proof.
  intros Context Live Promote Reset.
  exact (promote_n_then_reset_success promotionFuel resetFuel hashes
    AguaCheckerSourceProgram checker_nanon_push_growth st rank memo h f
    state promotionValues middle resetValues final
    checker_promotion_code Context Live checker_reset_code Promote Reset).
Qed.
End AguaLCheckerNamePromotionReset.
Print Assumptions AguaLCheckerNamePromotionReset.checker_promote_then_reset.
