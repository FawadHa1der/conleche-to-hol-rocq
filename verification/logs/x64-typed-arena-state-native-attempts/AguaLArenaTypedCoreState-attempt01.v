(** Concrete value records from pinned ConRon/Arena/CoreState.lean:65-173
    and ConRon/Arena/Monad.lean:83-112, vendored in con-agua commit
    25e131275d8e9df910c725eb770326f10a25a04e.

    These are the arena's typed-handle caches, not CachedState.CState's
    syntax-valued checker caches. Hash maps use CachedMap's finite-map value
    representation; hash-table layout and map validity are separate obligations.
    Pins.names uses the port's ordered-list representation of source arrays:
    order, length and out-of-bounds access are retained, with no default-filled
    name slots. These records do not by themselves define AState or CoreRef. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith Arith.PeanoNat.
From ConLeche Require Import Syntax CachedMap AguaLArenaHandle.
Import ListNotations AguaLArenaHandle.
Unset Implicit Arguments.
Module AguaLArenaTypedCoreState.

Definition EIdx := handle ExprKind.
Definition NIdx := handle NameKind.
Definition LIdx := handle LevelKind.
Definition LsIdx := handle LevelsKind.
Definition ArenaMap (K V : Type) := @CachedMap.Map K V.

(** No pair is sorted or quotiented by symmetry. Lean's product notation is
    right-associative, hence the explicit nesting of the three-part rule key.
    The per-call cursor/offset and bound values are unbounded source Nat. *)
Definition ExprPair := (EIdx * EIdx)%type.
Definition LevelPair := (LIdx * LIdx)%type.
Definition LevelsPair := (LsIdx * LsIdx)%type.
Definition ConstKey := (NIdx * LsIdx)%type.
Definition RuleKey := (NIdx * (NIdx * LsIdx))%type.
Definition OffsetKey := (EIdx * nat)%type.

(** Projection prefixes only disambiguate identically named Lean fields;
    their suffixes and order are the source fields. All six reduction/inference
    grades remain separate, including cheap projections and io inference. *)
Record ModeMemos := MkModeMemos {
  modeWhnfCoreC : ArenaMap EIdx EIdx;
  modeWhnfCoreCheapC : ArenaMap EIdx EIdx;
  modeWhnfC : ArenaMap EIdx EIdx;
  modeInferC : ArenaMap EIdx EIdx;
  modeInferIOC : ArenaMap EIdx EIdx;
  modeDefeqC : ArenaMap ExprPair bool
}.

Definition emptyModeMemos : ModeMemos := MkModeMemos [] [] [] [] [] [].

(** All fifteen source fields, in source order. In particular eagerMemos is
    stored separately from the six ordinary fields and the readback values
    are the existing source-syntax Level and Name types. *)
Record Caches := MkCaches {
  cacheWhnfCoreC : ArenaMap EIdx EIdx;
  cacheWhnfCoreCheapC : ArenaMap EIdx EIdx;
  cacheWhnfC : ArenaMap EIdx EIdx;
  cacheInferC : ArenaMap EIdx EIdx;
  cacheInferIOC : ArenaMap EIdx EIdx;
  cacheDefeqC : ArenaMap ExprPair bool;
  cacheLvlEqC : ArenaMap LevelPair bool;
  cacheLvlsEqC : ArenaMap LevelsPair bool;
  cacheConstTyC : ArenaMap ConstKey EIdx;
  cacheConstValC : ArenaMap ConstKey EIdx;
  cacheRuleRhsC : ArenaMap RuleKey EIdx;
  cacheReadLC : ArenaMap LIdx Syntax.Level;
  cacheReadNC : ArenaMap NIdx Syntax.Name;
  cacheReadLsC : ArenaMap LsIdx (list Syntax.Level);
  cacheEagerMemos : ModeMemos
}.

Definition emptyCaches : Caches :=
  MkCaches [] [] [] [] [] [] [] [] [] [] [] [] [] [] emptyModeMemos.

(** CoreState.lean:142-143 Caches.modeMemos. *)
Definition modeMemos (c : Caches) : ModeMemos :=
  MkModeMemos (cacheWhnfCoreC c) (cacheWhnfCoreCheapC c) (cacheWhnfC c)
    (cacheInferC c) (cacheInferIOC c) (cacheDefeqC c).

(** A transparent helper for the six-field record update used by the source
    Core.lean:3506-3531 eager entry/exit operations. The pinned source does not
    name this helper. It changes only the ordinary fields: an eagerMemos update
    is a distinct operation, as required by those source transactions. *)
Definition withModeMemos (c : Caches) (m : ModeMemos) : Caches :=
  MkCaches (modeWhnfCoreC m) (modeWhnfCoreCheapC m) (modeWhnfC m)
    (modeInferC m) (modeInferIOC m) (modeDefeqC m)
    (cacheLvlEqC c) (cacheLvlsEqC c) (cacheConstTyC c) (cacheConstValC c)
    (cacheRuleRhsC c) (cacheReadLC c) (cacheReadNC c) (cacheReadLsC c)
    (cacheEagerMemos c).

(** A concrete projection of every field outside the six ordinary mode
    tables. This includes the eager tables rather than hiding them in an
    uninterpreted frame parameter. *)
Definition cacheFrame (c : Caches) :=
  (cacheLvlEqC c, cacheLvlsEqC c, cacheConstTyC c, cacheConstValC c,
   cacheRuleRhsC c, cacheReadLC c, cacheReadNC c, cacheReadLsC c,
   cacheEagerMemos c).

Record Pins := MkPins {
  pinNames : list NIdx;
  pinReserved : list NIdx;
  pinEmptyLevels : LsIdx;
  pinZeroLevel : LIdx;
  pinSortOne : EIdx
}.

(** Source Pins.empty is unfilled: the zero words here do not assert that
    the corresponding interned values are present in the arena. *)
Definition emptyPins : Pins :=
  MkPins [] [] (@H LevelsKind 0%Z) (@H LevelKind 0%Z) (@H ExprKind 0%Z).

(** Monad.lean's ten per-call fields. The lifetime is intentionally distinct
    from Caches: these keys omit arguments fixed during one traversal, so
    subsequent top-level calls must install the appropriate empty tables. *)
Record Memos := MkMemos {
  memoInst1C : ArenaMap OffsetKey EIdx;
  memoInstLC : ArenaMap OffsetKey EIdx;
  memoLiftC : ArenaMap OffsetKey EIdx;
  memoAbs1C : ArenaMap OffsetKey EIdx;
  memoInst1LC : ArenaMap OffsetKey EIdx;
  memoInstLPC : ArenaMap OffsetKey EIdx;
  memoBvarBC : ArenaMap EIdx nat;
  memoFvarBC : ArenaMap EIdx nat;
  memoInstLPLC : ArenaMap LIdx LIdx;
  memoInstLPLsC : ArenaMap LsIdx LsIdx
}.

Definition emptyMemos : Memos := MkMemos [] [] [] [] [] [] [] [] [] [].

Theorem empty_mode_fields :
  modeWhnfCoreC emptyModeMemos = [] /\
  modeWhnfCoreCheapC emptyModeMemos = [] /\
  modeWhnfC emptyModeMemos = [] /\
  modeInferC emptyModeMemos = [] /\
  modeInferIOC emptyModeMemos = [] /\
  modeDefeqC emptyModeMemos = [].
Proof. repeat split; reflexivity. Qed.

Theorem empty_cache_fields :
  cacheWhnfCoreC emptyCaches = [] /\
  cacheWhnfCoreCheapC emptyCaches = [] /\
  cacheWhnfC emptyCaches = [] /\
  cacheInferC emptyCaches = [] /\
  cacheInferIOC emptyCaches = [] /\
  cacheDefeqC emptyCaches = [] /\
  cacheLvlEqC emptyCaches = [] /\
  cacheLvlsEqC emptyCaches = [] /\
  cacheConstTyC emptyCaches = [] /\
  cacheConstValC emptyCaches = [] /\
  cacheRuleRhsC emptyCaches = [] /\
  cacheReadLC emptyCaches = [] /\
  cacheReadNC emptyCaches = [] /\
  cacheReadLsC emptyCaches = [] /\
  cacheEagerMemos emptyCaches = emptyModeMemos.
Proof. repeat split; reflexivity. Qed.

Theorem empty_pin_fields :
  pinNames emptyPins = [] /\ pinReserved emptyPins = [] /\
  pinEmptyLevels emptyPins = @H LevelsKind 0%Z /\
  pinZeroLevel emptyPins = @H LevelKind 0%Z /\
  pinSortOne emptyPins = @H ExprKind 0%Z.
Proof. repeat split; reflexivity. Qed.

Theorem empty_memo_fields :
  memoInst1C emptyMemos = [] /\ memoInstLC emptyMemos = [] /\
  memoLiftC emptyMemos = [] /\ memoAbs1C emptyMemos = [] /\
  memoInst1LC emptyMemos = [] /\ memoInstLPC emptyMemos = [] /\
  memoBvarBC emptyMemos = [] /\ memoFvarBC emptyMemos = [] /\
  memoInstLPLC emptyMemos = [] /\ memoInstLPLsC emptyMemos = [].
Proof. repeat split; reflexivity. Qed.

Theorem mode_memos_fields c :
  modeWhnfCoreC (modeMemos c) = cacheWhnfCoreC c /\
  modeWhnfCoreCheapC (modeMemos c) = cacheWhnfCoreCheapC c /\
  modeWhnfC (modeMemos c) = cacheWhnfC c /\
  modeInferC (modeMemos c) = cacheInferC c /\
  modeInferIOC (modeMemos c) = cacheInferIOC c /\
  modeDefeqC (modeMemos c) = cacheDefeqC c.
Proof. repeat split; reflexivity. Qed.

Theorem with_mode_fields c m :
  cacheWhnfCoreC (withModeMemos c m) = modeWhnfCoreC m /\
  cacheWhnfCoreCheapC (withModeMemos c m) = modeWhnfCoreCheapC m /\
  cacheWhnfC (withModeMemos c m) = modeWhnfC m /\
  cacheInferC (withModeMemos c m) = modeInferC m /\
  cacheInferIOC (withModeMemos c m) = modeInferIOC m /\
  cacheDefeqC (withModeMemos c m) = modeDefeqC m.
Proof. repeat split; reflexivity. Qed.

Theorem with_mode_frame_fields c m :
  cacheLvlEqC (withModeMemos c m) = cacheLvlEqC c /\
  cacheLvlsEqC (withModeMemos c m) = cacheLvlsEqC c /\
  cacheConstTyC (withModeMemos c m) = cacheConstTyC c /\
  cacheConstValC (withModeMemos c m) = cacheConstValC c /\
  cacheRuleRhsC (withModeMemos c m) = cacheRuleRhsC c /\
  cacheReadLC (withModeMemos c m) = cacheReadLC c /\
  cacheReadNC (withModeMemos c m) = cacheReadNC c /\
  cacheReadLsC (withModeMemos c m) = cacheReadLsC c /\
  cacheEagerMemos (withModeMemos c m) = cacheEagerMemos c.
Proof. repeat split; reflexivity. Qed.

Theorem with_mode_frame c m : cacheFrame (withModeMemos c m) = cacheFrame c.
Proof. reflexivity. Qed.

Theorem empty_mode_memos : modeMemos emptyCaches = emptyModeMemos.
Proof. reflexivity. Qed.

Theorem mode_memos_with_mode_memos c m : modeMemos (withModeMemos c m) = m.
Proof. destruct m; reflexivity. Qed.

Theorem with_mode_memos_current c : withModeMemos c (modeMemos c) = c.
Proof. destruct c; reflexivity. Qed.

Theorem with_mode_memos_last c m n :
  withModeMemos (withModeMemos c m) n = withModeMemos c n.
Proof. reflexivity. Qed.

End AguaLArenaTypedCoreState.
Print Assumptions AguaLArenaTypedCoreState.empty_cache_fields.
Print Assumptions AguaLArenaTypedCoreState.empty_memo_fields.
Print Assumptions AguaLArenaTypedCoreState.with_mode_frame_fields.
Print Assumptions AguaLArenaTypedCoreState.mode_memos_with_mode_memos.
