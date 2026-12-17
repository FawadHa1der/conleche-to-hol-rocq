(** Use the real anonymous, string and number constructors.
    Each step starts with physical stores for names only. The
    semantic parent, when needed, follows from a finite read. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat Arith.Wf_nat
  ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaSlots
  AguaLArenaSchemaArrays AguaLArenaStoreReadFrame AguaCheckerSourceProgram
  X64CompilerBin AguaLAbiLayout AguaLPendingLqPath AguaLPendingSliceTrace
  AguaLPendingSliceHandoff AguaLPendingPinReadLevel AguaLPendingExprRows
  AguaLPendingMissScope AguaLPendingKeyValues AguaLPendingParamStartChain
  AguaLArenaNameGraph AguaLArenaNameStores AguaLArenaWordInternModel
  AguaLArenaNameMemoryInternSyntax AguaLArenaNameMemorySyntax
  AguaLArenaStoreReflag AguaLArenaNameReflag AguaLPendingParamStartRead
  AguaLPendingPromoteNames AguaLPendingPinFootprint
  AguaCheckerNullaryFind AguaCheckerNullaryPush AguaCheckerNullaryIntern
  AguaCheckerNumberFind AguaCheckerNumberPush AguaCheckerNumberIntern
  AguaCheckerStringRead AguaCheckerStringFind AguaCheckerStringPush AguaCheckerStringIntern.
Import ListNotations X64Words AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaSlots
  AguaLArenaSchemaArrays AguaLArenaStoreReadFrame
  X64CompilerBin AguaLAbiLayout AguaLPendingLqPath AguaLPendingSliceTrace
  AguaLPendingSliceHandoff AguaLPendingParamStartChain
  AguaLArenaNameGraph AguaLArenaNameStores AguaLArenaWordInternModel
  AguaLArenaNameMemoryInternSyntax AguaLArenaStoreReflag AguaLArenaNameReflag.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingParamNamesIntern.
Local Notation P := AguaCheckerSourceProgram.
Local Notation Named := AguaLPendingKeyValues.Named.

Definition Stores m := exists g, NameStores g m.
Lemma number_bases : WordBases (constructorSchema CNum) (W 134217728) (W 2281701376).
Proof. split;reflexivity. Qed.
Lemma string_bases : WordBases (constructorSchema CStr) (W 67108864) (W 2214592512).
Proof. split;reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram W U exec invoke set64.
Lemma cleared m : Stores m -> Stores (reflagMemory m (W 0)).
Proof. intros (g & Valid). eexists. exact (name_stores_reflag _ _ _ Valid). Qed.
Lemma anonymous k s vs t :
  Stores (heap s) -> invoke P (exec P k) "intern_nanon" [] s = Ok (vs,t) ->
  Stores (heap t) /\ Named (heap t) (hd (W 0) vs).
Proof.
  intros (g & Valid) Run.
  destruct (anon_memory_intern_syntax g P k "intern_nanon" "nanon_find" "nanon_push"
    checker_nanon_push_growth s vs t Valid checker_nanon_find_lookup checker_nanon_push_lookup
    checker_intern_nanon_lookup Run) as (_ & h & next & Out & _ & After & Name).
  subst vs. split;[exists next;exact After|]. do 2 eexists. exact Name.
Qed.
Lemma number k s p n vs t :
  Stores (heap s) -> Named (heap s) p ->
  invoke P (exec P k) "intern_nnum" [p;n] s = Ok (vs,t) ->
  Stores (heap t) /\ Named (heap t) (hd (W 0) vs).
Proof.
  intros (g & Valid) (nf & parent & Read) Run.
  destruct (number_memory_intern_syntax g parent nf P k "intern_nnum" "nnum_find" "nnum_push"
    (W 134217728) (W 2281701376) s p n vs t Valid Read number_bases
    checker_nnum_find_lookup checker_nnum_push_lookup checker_intern_nnum_lookup Run)
    as (_ & h & next & Out & _ & After & Name).
  subst vs. split;[exists next;exact After|]. do 2 eexists. exact Name.
Qed.
Lemma text k s p o n vs t :
  Stores (heap s) -> Named (heap s) p ->
  invoke P (exec P k) "intern_nstr" [p;o;n] s = Ok (vs,t) ->
  Stores (heap t) /\ Named (heap t) (hd (W 0) vs).
Proof.
  intros (g & Valid) (nf & parent & Read) Run.
  destruct (string_memory_intern_syntax g parent nf P k "intern_nstr" "lit_hash"
    "nstr_find" "nstr_match" "limbs_eq" "nstr_push" (W 67108864) (W 2214592512)
    s p o n vs t Valid Read string_bases checker_lit_hash_lookup checker_limbs_eq_lookup
    checker_nstr_match_lookup checker_nstr_find_lookup checker_nstr_push_lookup
    checker_intern_nstr_lookup Run) as (_ & h & next & Out & _ & After & Name).
  subst vs. split;[exists next;exact After|]. do 2 eexists. exact Name.
Qed.
Lemma persistent_call c k args s vs t :
  invoke P (exec P k) (AguaLPendingPromoteNames.main c) args s = Ok (vs,t) ->
  readWord (heap s) (tier0 1) (W 1) = W 0 ->
  Named (heap t) (hd (W 0) vs) -> Chain (heap t) (hd (W 0) vs).
Proof.
  intros Run Off. apply AguaLPendingParamStartRead.persistent.
  exact (eq_trans (AguaLPendingPinFootprint.flag _ _ _
    (AguaLPendingPromoteNames.frame c k args s vs t Run)) Off).
Qed.
End AguaLPendingParamNamesIntern.
