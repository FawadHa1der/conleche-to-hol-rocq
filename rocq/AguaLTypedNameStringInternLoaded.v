(** Source-only literal pinned intern_nstr and exact internNNode state lift.
    All six literal lookups are discharged by accepted staged-program
    certificates. The raw parent word retains its real UInt32 fit bound.
    Ordinary mode discharges the flag-zero slice condition; promotion callers
    use the explicit condition. Successful finite L execution only. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaHandle AguaLCoreGrowth
 AguaLArenaNameStores AguaLArenaNameStringSlices AguaLArenaTypedNameLevelStore
 AguaLArenaTypedNameOperations AguaLArenaTypedNameProjection AguaLArenaTypedNameWF
 AguaLArenaTypedNameInternAppend AguaLArenaTypedNameStringBytes AguaLArenaTypedState
 AguaLArenaTypedNameInternState AguaLTypedNameStringQuery AguaLTypedNameStringIntern
 AguaCheckerSourceProgram AguaCheckerStringRead AguaCheckerStringFind AguaCheckerStringPush AguaCheckerStringIntern.
Import ListNotations X64Words AguaL AguaLArenaHandle AguaLCoreGrowth
 AguaLArenaNameStores AguaLArenaNameStringSlices AguaLArenaTypedNameLevelStore
 AguaLArenaTypedNameOperations AguaLArenaTypedNameProjection AguaLArenaTypedNameWF
 AguaLArenaTypedNameInternAppend AguaLArenaTypedNameStringBytes AguaLArenaTypedState
 AguaLArenaTypedNameInternState AguaLTypedNameStringQuery AguaLTypedNameStringIntern.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLTypedNameStringInternLoaded.
Local Opaque AguaCheckerSourceProgram.

Theorem intern_nstr hashes st rank parent payload fuel state offset length values final :
 NWFAt hashes st rank -> NStoreNumbersFit st -> NStoreStringsValid st ->
 NViewOK st(NString parent payload) -> NameStores(nStoreGraph st)(heap state) ->
 NameStringSlices(heap state) -> StringQuery(heap state)offset length payload ->
 (scratchFlag(heap state)=W 0 -> U offset<1099511627776) ->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"intern_nstr"
  [encode parent;offset;length]state=Ok(values,final) ->
 exists h ns,ConcreteStringIntern hashes st rank parent payload state values final h ns.
Proof.
 intros WF Fits Strings Valid Stores Slices Query Offset Run.
 exact(string_intern_full hashes st rank parent payload AguaCheckerSourceProgram fuel
  "intern_nstr" "lit_hash" "nstr_find" "nstr_match" "limbs_eq" "nstr_push"
  (W 67108864)(W 2214592512)state offset length values final
  WF Fits Strings Valid Stores Slices Query Offset ltac:(split;reflexivity)
  checker_lit_hash_lookup checker_limbs_eq_lookup checker_nstr_match_lookup
  checker_nstr_find_lookup checker_nstr_push_lookup checker_intern_nstr_lookup Run).
Qed.

Theorem intern_nstr_raw hashes st rank pre payload fuel state offset length values final :
 NWFAt hashes st rank -> NStoreNumbersFit st -> NStoreStringsValid st ->
 NViewOK st(NString(@decode NameKind pre)payload) -> NameStores(nStoreGraph st)(heap state) ->
 NameStringSlices(heap state) -> StringQuery(heap state)offset length payload ->
 (scratchFlag(heap state)=W 0 -> U offset<1099511627776) -> U pre<hmodulus ->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"intern_nstr"
  [pre;offset;length]state=Ok(values,final) ->
 exists h ns,ConcreteStringIntern hashes st rank(@decode NameKind pre)payload state values final h ns.
Proof.
 intros WF Fits Strings Valid Stores Slices Query Offset Pre Run.
 apply intern_nstr with(fuel:=fuel)(offset:=offset)(length:=length);try assumption.
 rewrite(encode_decode NameKind pre Pre);exact Run.
Qed.

Theorem intern_nstr_mode hashes st rank parent payload fuel state offset length values final :
 NWFAt hashes st rank -> NStoreNumbersFit st -> NStoreStringsValid st ->
 NViewOK st(NString parent payload) -> NameStores(nStoreGraph st)(heap state) ->
 NameStringSlices(heap state) -> StringQuery(heap state)offset length payload -> CoreModeOK(heap state) ->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"intern_nstr"
  [encode parent;offset;length]state=Ok(values,final) ->
 exists h ns,ConcreteStringIntern hashes st rank parent payload state values final h ns.
Proof.
 intros WF Fits Strings Valid Stores Slices Query Mode Run.
 apply intern_nstr with(fuel:=fuel)(offset:=offset)(length:=length);try assumption.
 exact(mode_slice_zero(heap state)offset length Mode(proj1 Query)).
Qed.

Theorem intern_nstr_am hashes a rank parent payload fuel state offset length values final :
 NWFAt hashes(eNames(arenaStore a))rank -> NStoreNumbersFit(eNames(arenaStore a)) ->
 NStoreStringsValid(eNames(arenaStore a)) -> NViewOK(eNames(arenaStore a))(NString parent payload) ->
 NameStores(nStoreGraph(eNames(arenaStore a)))(heap state) -> NameStringSlices(heap state) ->
 StringQuery(heap state)offset length payload ->
 (scratchFlag(heap state)=W 0 -> U offset<1099511627776) ->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"intern_nstr"
  [encode parent;offset;length]state=Ok(values,final) ->
 exists h ns,ConcreteStringIntern hashes(eNames(arenaStore a))rank parent payload state values final h ns /\
 internNNode hashes(NString parent payload)a=ArenaOK(h,withArenaNames a ns).
Proof.
 intros WF Fits Strings Valid Stores Slices Query Offset Run.
 exact(string_intern_am hashes a rank parent payload AguaCheckerSourceProgram fuel
  "intern_nstr" "lit_hash" "nstr_find" "nstr_match" "limbs_eq" "nstr_push"
  (W 67108864)(W 2214592512)state offset length values final
  WF Fits Strings Valid Stores Slices Query Offset ltac:(split;reflexivity)
  checker_lit_hash_lookup checker_limbs_eq_lookup checker_nstr_match_lookup
  checker_nstr_find_lookup checker_nstr_push_lookup checker_intern_nstr_lookup Run).
Qed.

Theorem intern_nstr_raw_am hashes a rank pre payload fuel state offset length values final :
 NWFAt hashes(eNames(arenaStore a))rank -> NStoreNumbersFit(eNames(arenaStore a)) ->
 NStoreStringsValid(eNames(arenaStore a)) -> NViewOK(eNames(arenaStore a))(NString(@decode NameKind pre)payload) ->
 NameStores(nStoreGraph(eNames(arenaStore a)))(heap state) -> NameStringSlices(heap state) ->
 StringQuery(heap state)offset length payload ->
 (scratchFlag(heap state)=W 0 -> U offset<1099511627776) -> U pre<hmodulus ->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"intern_nstr"
  [pre;offset;length]state=Ok(values,final) ->
 exists h ns,ConcreteStringIntern hashes(eNames(arenaStore a))rank(@decode NameKind pre)payload
  state values final h ns /\
 internNNode hashes(NString(@decode NameKind pre)payload)a=ArenaOK(h,withArenaNames a ns).
Proof.
 intros WF Fits Strings Valid Stores Slices Query Offset Pre Run.
 apply intern_nstr_am with(fuel:=fuel)(offset:=offset)(length:=length);try assumption.
 rewrite(encode_decode NameKind pre Pre);exact Run.
Qed.

End AguaLTypedNameStringInternLoaded.
Print Assumptions AguaLTypedNameStringInternLoaded.intern_nstr.
Print Assumptions AguaLTypedNameStringInternLoaded.intern_nstr_raw.
Print Assumptions AguaLTypedNameStringInternLoaded.intern_nstr_mode.
Print Assumptions AguaLTypedNameStringInternLoaded.intern_nstr_am.
Print Assumptions AguaLTypedNameStringInternLoaded.intern_nstr_raw_am.
