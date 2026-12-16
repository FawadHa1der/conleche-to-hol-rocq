(** Instantiate the statement preconditions for the real closure of
    intern_all_pins. Even a path ending in an unsuccessful suffix, or a
    call into the scratch arm, receives the correctly bounded slice. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat Arith.Wf_nat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaPool
  AguaLArenaPoolPrefix AguaLPendingGraphState AguaLPendingPinLiteral AguaLPendingLqPath AguaLPendingPinEffects
  AguaLPendingPinSlices AguaLPendingPinScope AguaLPendingPinProduce AguaLPendingPinConsumers
  AguaLPendingPinResources AguaLFrontStrPutPool
  AguaCheckerSourceProgram AguaCheckerSourcePart025 AguaCheckerSourcePart045.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaPool
  AguaLArenaPoolPrefix AguaLPendingGraphState AguaLPendingPinLiteral AguaLPendingLqPath AguaLPendingPinEffects
  AguaLPendingPinSlices AguaLPendingPinScope AguaLPendingPinProduce AguaLPendingPinConsumers
  AguaLPendingPinResources AguaLFrontStrPutPool.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingPinReach.
Local Notation P := AguaCheckerSourceProgram.

Lemma intern_lit_code : lookup P "intern_lit" = Some AguaCheckerSourceFn0819.
Proof. reflexivity. Qed.
Lemma intern_ls_code : lookup P "intern_ls" = Some AguaCheckerSourceFn0821.
Proof. reflexivity. Qed.
Lemma intern_nstr_code : lookup P "intern_nstr" = Some AguaCheckerSourceFn0826.
Proof. reflexivity. Qed.
Lemma rom_lit_code : lookup P "rom_lit" = Some AguaCheckerSourceFn1454.
Proof. reflexivity. Qed.
Lemma rom_levels_code : lookup P "rom_levels" = Some AguaCheckerSourceFn1452.
Proof. reflexivity. Qed.
Lemma rom_name_code : lookup P "rom_name" = Some AguaCheckerSourceFn1456.
Proof. reflexivity. Qed.

Local Opaque AguaCheckerSourceProgram invoke exec W U.
Theorem bodies : Bodies.
Proof.
  intros f fd k m xs ReadyIn Lookup.
  destruct (special f) eqn:Special.
  - unfold special in Special. apply existsb_exists in Special as (g & InList & Same).
    apply String.eqb_eq in Same. subst f.
    destruct InList as [E|[E|[E|[E|[E|[E|[]]]]]]]; subst g.
    + rewrite intern_lit_code in Lookup. injection Lookup as Eq. subst fd.
      exact (intern_lit _ _ _ ReadyIn).
    + rewrite intern_ls_code in Lookup. injection Lookup as Eq. subst fd.
      exact (intern_ls _ _ _ ReadyIn).
    + rewrite intern_nstr_code in Lookup. injection Lookup as Eq. subst fd.
      exact (intern_nstr _ _ _ ReadyIn).
    + rewrite rom_lit_code in Lookup. injection Lookup as Eq. subst fd.
      exact (rom_lit _ _ _).
    + rewrite rom_levels_code in Lookup. injection Lookup as Eq. subst fd.
      exact (rom_levels _ _ _).
    + rewrite rom_name_code in Lookup. injection Lookup as Eq. subst fd.
      exact (rom_name _ _ _).
  - exact (usual _ _ _ (AguaLPendingPinScope.closed _ verified f fd Lookup (proj1 ReadyIn) Special)).
Qed.

Lemma storage m : Resources m -> Storage m.
Proof.
  intros [OK _]. exact (conj (pool_ok_small _ OK) (proj1 OK)).
Qed.

Theorem lit_push_bound fuel initial owner k outputs args s tail :
  site fuel initial owner (Datatypes.S k) (Call outputs "lit_push" args) s ->
  evalArgs args s = Ok (W 0 :: tail) -> Resources (heap s) ->
  Slice (heap s) tail.
Proof.
  intros Path Args Live.
  exact (proj2 (reached _ _ _ _ _ _ _ _ _ bodies Path Args) (storage _ Live)).
Qed.

Theorem ls_push_bound fuel initial owner k outputs args s tail :
  site fuel initial owner (Datatypes.S k) (Call outputs "ls_push" args) s ->
  evalArgs args s = Ok (W 0 :: tail) -> Resources (heap s) ->
  Slice (heap s) tail.
Proof.
  intros Path Args Live.
  exact (proj2 (reached _ _ _ _ _ _ _ _ _ bodies Path Args) (storage _ Live)).
Qed.

Theorem nstr_push_bound fuel initial owner k outputs args s tail :
  site fuel initial owner (Datatypes.S k) (Call outputs "nstr_push" args) s ->
  evalArgs args s = Ok (W 0 :: tail) -> Resources (heap s) ->
  Slice (heap s) (tl tail).
Proof.
  intros Path Args Live.
  exact (proj2 (reached _ _ _ _ _ _ _ _ _ bodies Path Args) (storage _ Live)).
Qed.


End AguaLPendingPinReach.
Print Assumptions AguaLPendingPinReach.bodies
  AguaLPendingPinReach.storage
  AguaLPendingPinReach.lit_push_bound
  AguaLPendingPinReach.ls_push_bound
  AguaLPendingPinReach.nstr_push_bound.
