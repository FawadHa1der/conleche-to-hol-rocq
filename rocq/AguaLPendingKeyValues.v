(** A worker level result must have a syntax-level denotation. Retain
    the name decoder through the actual interner calls. In particular
    both operands of a packed interner use one common name fuel. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith.
From ConLeche Require Import Syntax X64Words AguaL AguaLArenaLevelGraph AguaLArenaLevelStores
  AguaLArenaLevelMetadataPreservation AguaLArenaLevelGraphExtension AguaLArenaLevelGraphClosed
  AguaLArenaLevelPhysicalNodes AguaLArenaLevelDenotation AguaLArenaLevelDenotationExtension
  AguaLArenaLevelDenotationProof AguaLArenaLevelSyntax AguaLArenaPhysicalLevelDenotation
  AguaLArenaNameMemorySyntax AguaLArenaNameSyntax AguaLArenaNameLevelInvariant
  AguaLPendingGraphState AguaLPendingWorkerGraphFlow AguaLPendingWorkerGraphEffects
  AguaLPendingChildRead AguaLPendingRomZeroInvoke AguaLPendingRomSuccInvoke
  AguaLPendingRomBinaryInvoke AguaLPendingRomParamInvoke
  AguaCheckerSourceProgram AguaLPendingLevelZero AguaLPendingLevelSucc
  AguaLPendingLevelParam AguaLPendingLevelMax AguaLPendingLevelIMax AguaCheckerSourcePart053.
Import ListNotations X64Words AguaL AguaLArenaLevelGraph AguaLArenaLevelStores
  AguaLArenaLevelMetadataPreservation AguaLArenaLevelGraphExtension AguaLArenaLevelGraphClosed
  AguaLArenaLevelPhysicalNodes AguaLArenaLevelDenotation AguaLArenaLevelDenotationExtension
  AguaLArenaLevelDenotationProof AguaLArenaLevelSyntax AguaLArenaPhysicalLevelDenotation
  AguaLArenaNameMemorySyntax AguaLArenaNameSyntax AguaLArenaNameLevelInvariant
  AguaLPendingGraphState AguaLPendingWorkerGraphFlow AguaLPendingWorkerGraphEffects
  AguaLPendingRomZeroInvoke AguaLPendingRomSuccInvoke
  AguaLPendingRomBinaryInvoke AguaLPendingRomParamInvoke.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingKeyValues.
Local Notation P := AguaCheckerSourceProgram.
Module C := AguaLPendingChildRead.
Local Opaque AguaCheckerSourceProgram U W exec invoke.

Definition Named m n := exists nf name, denoteMemorySyntaxName m nf n = Some name.

Lemma decoded y m h :
  Observed y m -> Readable m h ->
  exists nf a, LevelDenotes Syntax.Name (denoteMemorySyntaxName m nf) (lg y) h a.
Proof.
  intros [State _] (nf & lf & u & Read).
  rewrite (physical_level_syntax_readback _ _ _ (invariant_levels _ _ _ State)) in Read.
  unfold denoteSyntaxLevel in Read.
  destruct (denoteLevel Syntax.Name (denoteMemorySyntaxName m nf) (lg y) lf h)
    as [tree|] eqn:Tree;[|discriminate].
  exists nf,tree. exact (denote_level_sound _ _ _ _ _ _ Tree).
Qed.

Lemma lift y m a b :
  Observed y m -> (a <= b)%nat ->
  NameDecoderExtend Syntax.Name (denoteMemorySyntaxName m a) (denoteMemorySyntaxName m b).
Proof.
  intros [State _] Le h n.
  rewrite (name_memory_syntax_readback _ _ a _ (invariant_names _ _ _ State)),
    (name_memory_syntax_readback _ _ b _ (invariant_names _ _ _ State)).
  exact (syntax_name_mono _ _ _ _ _ Le).
Qed.

Lemma pair y m u v :
  Observed y m -> Readable m u -> Readable m v ->
  exists nf a b,
    LevelDenotes Syntax.Name (denoteMemorySyntaxName m nf) (lg y) u a /\
    LevelDenotes Syntax.Name (denoteMemorySyntaxName m nf) (lg y) v b.
Proof.
  intros Seen Uread Vread.
  destruct (decoded _ _ _ Seen Uread) as (n & a & A).
  destruct (decoded _ _ _ Seen Vread) as (p & b & B).
  exists (Nat.max n p),a,b. split.
  - exact (level_denotes_extend _ _ _ _ _ _ _ (lift _ _ _ _ Seen (Nat.le_max_l n p))
      (fun _ _ _ H => H) A).
  - exact (level_denotes_extend _ _ _ _ _ _ _ (lift _ _ _ _ Seen (Nat.le_max_r n p))
      (fun _ _ _ H => H) B).
Qed.

Lemma finish y m t g nf h a :
  Observed y m -> C.Post m t -> LevelStores g t ->
  LevelDenotes Syntax.Name (denoteMemorySyntaxName m nf) g h a -> Readable t h.
Proof.
  intros Seen [_ Keep] Stores Tree.
  destruct (Keep y Seen) as (z & [New _] & Names & _).
  destruct Seen as [Old _].
  assert (Same : NameDecoderExtend Syntax.Name
    (denoteMemorySyntaxName m nf) (denoteMemorySyntaxName t nf)).
  { intros x n. exact (name_memory_syntax_extend _ _ _ _ nf x n
      (invariant_names _ _ _ Old) (invariant_names _ _ _ New) Names). }
  pose proof (level_denotes_extend _ _ _ g g _ _ Same (fun _ _ _ V => V) Tree) as Current.
  destruct (proj1 (level_denotes_iff _ _ _ _ _) Current) as [lf Level].
  exists nf,lf,(treeToSyntax a). rewrite (physical_level_syntax_readback _ _ _ Stores).
  unfold denoteSyntaxLevel. rewrite Level. reflexivity.
Qed.

Lemma zero k s vs t :
  C.Good (heap s) -> C.Post (heap s) (heap t) ->
  invoke P (exec P k) "intern_zero" [] s = Ok (vs,t) ->
  Readable (heap t) (hd (W 0) vs).
Proof.
  intros [_ [y Seen]] Post Call. set (nf := O).
  pose proof (invariant_levels _ _ _ (proj1 Seen)) as Stores.
  pose proof (invariant_graph _ _ _ (proj1 Seen)) as Built.
  destruct (zero_invoke_full Syntax.Name (denoteMemorySyntaxName (heap s) nf) (lg y) P k
    "intern_zero" "zero_find" "zero_push"
    (AguaLPendingLevelZero.growth (body AguaCheckerSourceFn1722)) s (levelScratchOpen (lg y)) vs t
    Stores Built (level_stores_observed _ _ Stores)
    (proj1 Stores)
    AguaLPendingLevelZero.find_code AguaLPendingLevelZero.push_code
    AguaLPendingLevelZero.intern_code Call)
    as (Back & h & Reply & next & _ & _ & After & Tree).
  subst vs. exact (finish _ _ _ _ _ _ _ Seen Post After Tree).
Qed.

Lemma param k s name vs t :
  C.Good (heap s) -> C.Post (heap s) (heap t) ->
  Named (heap s) name ->
  invoke P (exec P k) "intern_param" [name] s = Ok (vs,t) ->
  Readable (heap t) (hd (W 0) vs).
Proof.
  intros [_ [y Seen]] Post (nf & decodedName & Decoded) Call.
  pose proof (invariant_levels _ _ _ (proj1 Seen)) as Stores.
  pose proof (invariant_graph _ _ _ (proj1 Seen)) as Built.
  destruct (param_invoke_full Syntax.Name (denoteMemorySyntaxName (heap s) nf) (lg y) P k
    "intern_param" "param_find" "param_push" (W 268435456) (W 2415919104)
    s name decodedName (levelScratchOpen (lg y)) vs t
    Stores Built (level_stores_observed _ _ Stores) Decoded
    ltac:(split;reflexivity) (proj2 (proj2 (proj2 (proj2 Stores))))
    AguaLPendingLevelParam.find_code AguaLPendingLevelParam.push_code
    AguaLPendingLevelParam.intern_code Call)
    as (Back & h & Reply & next & _ & _ & After & Tree).
  subst vs. exact (finish _ _ _ _ _ _ _ Seen Post After Tree).
Qed.

Lemma succ k s a vs t :
  C.Good (heap s) -> C.Post (heap s) (heap t) ->
  Readable (heap s) a ->
  invoke P (exec P k) "intern_succ" [a] s = Ok (vs,t) ->
  Readable (heap t) (hd (W 0) vs).
Proof.
  intros [_ [y Seen]] Post Child Call.
  destruct (decoded _ _ _ Seen Child) as (nf & tra & Da).
  pose proof (invariant_levels _ _ _ (proj1 Seen)) as Stores.
  pose proof (invariant_graph _ _ _ (proj1 Seen)) as Built.
  destruct (succ_invoke_full Syntax.Name (denoteMemorySyntaxName (heap s) nf) (lg y) P k
    "intern_succ" "succ_find" "succ_push" (W 67108864) (W 2214592512)
    s a tra (levelScratchOpen (lg y)) vs t
    Stores Built (level_stores_observed _ _ Stores) Da
    ltac:(split;reflexivity) (proj1 (proj2 Stores))
    AguaLPendingLevelSucc.find_code AguaLPendingLevelSucc.push_code
    AguaLPendingLevelSucc.intern_code Call)
    as (Back & h & Reply & next & _ & _ & After & Tree).
  subst vs. exact (finish _ _ _ _ _ _ _ Seen Post After Tree).
Qed.

Lemma max k s a b vs t :
  C.Good (heap s) -> C.Post (heap s) (heap t) ->
  Readable (heap s) a -> Readable (heap s) b ->
  invoke P (exec P k) "intern_max" [a;b] s = Ok (vs,t) ->
  Readable (heap t) (hd (W 0) vs).
Proof.
  intros [_ [y Seen]] Post A B Call.
  destruct (pair _ _ _ _ Seen A B) as (nf & tra & trb & Da & Db).
  pose proof (invariant_levels _ _ _ (proj1 Seen)) as Stores.
  pose proof (invariant_graph _ _ _ (proj1 Seen)) as Built.
  destruct (binary_invoke_full Syntax.Name (denoteMemorySyntaxName (heap s) nf) (lg y) false P k
    "intern_max" "max_find" "max_push" (W 134217728) (W 2281701376)
    s a b tra trb (levelScratchOpen (lg y)) vs t
    Stores Built (level_stores_observed _ _ Stores) Da Db
    ltac:(split;reflexivity) (proj1 (proj2 (proj2 Stores)))
    AguaLPendingLevelMax.find_code AguaLPendingLevelMax.push_code
    AguaLPendingLevelMax.intern_code Call)
    as (Back & h & Reply & next & _ & _ & After & Tree).
  subst vs. exact (finish _ _ _ _ _ _ _ Seen Post After Tree).
Qed.

Lemma imax k s a b vs t :
  C.Good (heap s) -> C.Post (heap s) (heap t) ->
  Readable (heap s) a -> Readable (heap s) b ->
  invoke P (exec P k) "intern_imax" [a;b] s = Ok (vs,t) ->
  Readable (heap t) (hd (W 0) vs).
Proof.
  intros [_ [y Seen]] Post A B Call.
  destruct (pair _ _ _ _ Seen A B) as (nf & tra & trb & Da & Db).
  pose proof (invariant_levels _ _ _ (proj1 Seen)) as Stores.
  pose proof (invariant_graph _ _ _ (proj1 Seen)) as Built.
  destruct (binary_invoke_full Syntax.Name (denoteMemorySyntaxName (heap s) nf) (lg y) true P k
    "intern_imax" "imax_find" "imax_push" (W 201326592) (W 2348810240)
    s a b tra trb (levelScratchOpen (lg y)) vs t
    Stores Built (level_stores_observed _ _ Stores) Da Db
    ltac:(split;reflexivity) (proj1 (proj2 (proj2 (proj2 Stores))))
    AguaLPendingLevelIMax.find_code AguaLPendingLevelIMax.push_code
    AguaLPendingLevelIMax.intern_code Call)
    as (Back & h & Reply & next & _ & _ & After & Tree).
  subst vs. exact (finish _ _ _ _ _ _ _ Seen Post After Tree).
Qed.

End AguaLPendingKeyValues.
Print Assumptions AguaLPendingKeyValues.param AguaLPendingKeyValues.imax.
