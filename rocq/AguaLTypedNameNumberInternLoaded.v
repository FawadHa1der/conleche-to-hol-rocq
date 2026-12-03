(** Literal pinned intern_nnum and its exact internNNode lift. All source
    lookup certificates are discharged here. The raw-word entry retains the
    legitimate parent-handle bound; the numeric argument is a full UInt64
    with its Nat meaning Z.to_nat(U num), requiring no extra query bound.
    This is source-interpreter partial correctness, not native totality. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
 AguaLArenaNameStores AguaLArenaTypedNameLevelStore AguaLArenaTypedNameOperations AguaLArenaTypedNameProjection
 AguaLArenaTypedNameWF AguaLArenaTypedNameInternAppend AguaLArenaTypedState AguaLArenaTypedNameInternState
 AguaLTypedNameNumberInternModel AguaLTypedNameNumberIntern
 AguaCheckerSourceProgram AguaCheckerNumberFind AguaCheckerNumberPush AguaCheckerNumberIntern.
Import ListNotations X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
 AguaLArenaNameStores AguaLArenaTypedNameLevelStore AguaLArenaTypedNameOperations AguaLArenaTypedNameProjection
 AguaLArenaTypedNameWF AguaLArenaTypedNameInternAppend AguaLArenaTypedState AguaLArenaTypedNameInternState
 AguaLTypedNameNumberInternModel AguaLTypedNameNumberIntern.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLTypedNameNumberInternLoaded.
Local Opaque AguaCheckerSourceProgram.

Theorem intern_nnum hashes st rank parent num fuel s values final :
 NWFAt hashes st rank -> NStoreNumbersFit st -> NViewOK st(numberQuery parent num) ->
 NameStores(nStoreGraph st)(heap s) ->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"intern_nnum"[encode parent;num]s=
  Ok(values,final) ->
 exists h ns,ConcreteNumberIntern hashes st rank parent num s values final h ns.
Proof.
 intros WF Fits Valid Stores Run.
 exact(number_intern_full hashes st rank parent num AguaCheckerSourceProgram fuel
  "intern_nnum" "nnum_find" "nnum_push"(W 134217728)(W 2281701376)s values final
  WF Fits Valid Stores ltac:(split;reflexivity)
  checker_nnum_find_lookup checker_nnum_push_lookup checker_intern_nnum_lookup Run).
Qed.

Theorem intern_nnum_raw hashes st rank pre num fuel s values final :
 NWFAt hashes st rank -> NStoreNumbersFit st -> NViewOK st(numberQuery(@decode NameKind pre)num) ->
 NameStores(nStoreGraph st)(heap s) -> U pre<hmodulus ->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"intern_nnum"[pre;num]s=
  Ok(values,final) ->
 exists h ns,ConcreteNumberIntern hashes st rank(@decode NameKind pre)num s values final h ns.
Proof.
 intros WF Fits Valid Stores Pre Run;apply intern_nnum with(fuel:=fuel);try assumption.
 rewrite(encode_decode NameKind pre Pre);exact Run.
Qed.

Theorem intern_nnum_am hashes a rank parent num fuel s values final :
 NWFAt hashes(eNames(arenaStore a))rank -> NStoreNumbersFit(eNames(arenaStore a)) ->
 NViewOK(eNames(arenaStore a))(numberQuery parent num) ->
 NameStores(nStoreGraph(eNames(arenaStore a)))(heap s) ->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"intern_nnum"[encode parent;num]s=
  Ok(values,final) ->
 exists h ns,ConcreteNumberIntern hashes(eNames(arenaStore a))rank parent num s values final h ns /\
 internNNode hashes(numberQuery parent num)a=ArenaOK(h,withArenaNames a ns).
Proof.
 intros WF Fits Valid Stores Run.
 exact(number_intern_am hashes a rank parent num AguaCheckerSourceProgram fuel
  "intern_nnum" "nnum_find" "nnum_push"(W 134217728)(W 2281701376)s values final
  WF Fits Valid Stores ltac:(split;reflexivity)
  checker_nnum_find_lookup checker_nnum_push_lookup checker_intern_nnum_lookup Run).
Qed.

Theorem intern_nnum_raw_am hashes a rank pre num fuel s values final :
 NWFAt hashes(eNames(arenaStore a))rank -> NStoreNumbersFit(eNames(arenaStore a)) ->
 NViewOK(eNames(arenaStore a))(numberQuery(@decode NameKind pre)num) ->
 NameStores(nStoreGraph(eNames(arenaStore a)))(heap s) -> U pre<hmodulus ->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"intern_nnum"[pre;num]s=
  Ok(values,final) ->
 exists h ns,ConcreteNumberIntern hashes(eNames(arenaStore a))rank(@decode NameKind pre)num
  s values final h ns /\
 internNNode hashes(numberQuery(@decode NameKind pre)num)a=ArenaOK(h,withArenaNames a ns).
Proof.
 intros WF Fits Valid Stores Pre Run;apply intern_nnum_am with(fuel:=fuel);try assumption.
 rewrite(encode_decode NameKind pre Pre);exact Run.
Qed.

End AguaLTypedNameNumberInternLoaded.
Print Assumptions AguaLTypedNameNumberInternLoaded.intern_nnum.
Print Assumptions AguaLTypedNameNumberInternLoaded.intern_nnum_raw.
Print Assumptions AguaLTypedNameNumberInternLoaded.intern_nnum_am.
Print Assumptions AguaLTypedNameNumberInternLoaded.intern_nnum_raw_am.
