(** For the pin reader we interpret level parameters by their stored raw
    name handles. Each successful interner returns a finite tree and
    extends the same physical level stores. The construction hypothesis
    comes from the pre-installation NameLevelState, before scratch reset. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaLevelGraph AguaLArenaLevelStores
  AguaLArenaLevelConstruction AguaLArenaLevelGraphExtension AguaLArenaLevelGraphClosed
  AguaLArenaLevelPhysicalNodes AguaLArenaLevelDenotation AguaLArenaLevelDenotationExtension
  AguaLArenaLevelMetadataSemantics AguaLArenaZeroInvokeFull AguaLArenaSuccInvokeFull
  AguaLArenaBinaryInvokeFull AguaLArenaParamInvokeFull
  AguaCheckerSourceProgram AguaLPendingLevelZero AguaLPendingLevelSucc
  AguaLPendingLevelParam AguaLPendingLevelMax AguaLPendingLevelIMax AguaCheckerSourcePart053.
Import ListNotations X64Words AguaL AguaLArenaLevelGraph AguaLArenaLevelStores
  AguaLArenaLevelConstruction AguaLArenaLevelGraphExtension AguaLArenaLevelGraphClosed
  AguaLArenaLevelPhysicalNodes AguaLArenaLevelDenotation AguaLArenaLevelDenotationExtension
  AguaLArenaLevelMetadataSemantics AguaLArenaZeroInvokeFull AguaLArenaSuccInvokeFull
  AguaLArenaBinaryInvokeFull AguaLArenaParamInvokeFull.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingPinTrees.
Local Notation P := AguaCheckerSourceProgram.

Definition Ready g m := LevelConstructed g /\ LevelStores g m.
Definition Has g h := exists tree, LevelDenotes word (@Some word) g h tree.
Definition Live m := exists g, Ready g m.
Definition Value m h := exists g, Ready g m /\ Has g h.
Definition Pair m a b := exists g, Ready g m /\ Has g a /\ Has g b.
Definition Result g m v := exists next, Ready next m /\ LevelViewsExtend g next /\ Has next v.

Lemma extend g next h :
  LevelViewsExtend g next -> Has g h -> Has next h.
Proof.
  intros E [tree D]. exists tree.
  exact (level_denotes_extend word (@Some word) (@Some word) g next h tree
    (fun _ _ V => V) E D).
Qed.

Lemma visible g m h : LevelStores g m -> Value m h -> LevelPresent g h.
Proof.
  intros At (old & [_ Before] & tree & D).
  destruct (level_denotes_view _ _ _ _ _ D) as (node & d & View).
  pose proof (physical_level_view_stores old m h Before) as Match.
  rewrite View,(physical_level_view_stores g m h At) in Match.
  destruct (levelView g h) as [[n meta]|] eqn:Read; [|discriminate Match].
  exists n,meta. exact Read.
Qed.

Lemma together g next last : LevelViewsExtend g next -> LevelViewsExtend next last ->
  LevelViewsExtend g last.
Proof. intros A B h node d V. exact (B h node d (A h node d V)). Qed.

Lemma later g next m v :
  LevelViewsExtend g next -> Result next m v -> Result g m v.
Proof.
  intros A (last & R & B & V). exists last. exact (conj R (conj (together _ _ _ A B) V)).
Qed.

Local Opaque AguaCheckerSourceProgram invoke exec U W.

Lemma zero_value g k s vs t :
  Ready g (heap s) ->
  invoke P (exec P k) "intern_zero" [] s = Ok (vs,t) ->
  locals t = locals s /\ exists h, vs = [h] /\ Result g (heap t) h.
Proof.
  intros [Built Stores] Call.
  destruct (zero_invoke_full word (@Some word) g P k
    "intern_zero" "zero_find" "zero_push"
    (AguaLPendingLevelZero.growth (body AguaCheckerSourceFn1722)) s (levelScratchOpen g) vs t
    Stores Built (level_stores_observed _ _ Stores)
    (proj1 Stores)
    AguaLPendingLevelZero.find_code AguaLPendingLevelZero.push_code
    AguaLPendingLevelZero.intern_code Call)
    as (Back & h & Reply & next & E & Build & After & Tree).
  split; [exact Back|]. exists h. split; [exact Reply|].
  exists next. split; [exact (conj Build After)|]. split; [exact E|].
  eexists. exact Tree.
Qed.

Lemma param_value g k s name vs t :
  Ready g (heap s) ->
  invoke P (exec P k) "intern_param" [name] s = Ok (vs,t) ->
  locals t = locals s /\ exists h, vs = [h] /\ Result g (heap t) h.
Proof.
  intros [Built Stores] Call.
  destruct (param_invoke_full word (@Some word) g P k
    "intern_param" "param_find" "param_push" (W 268435456) (W 2415919104)
    s name name (levelScratchOpen g) vs t
    Stores Built (level_stores_observed _ _ Stores) eq_refl
    ltac:(split;reflexivity) (proj2 (proj2 (proj2 (proj2 Stores))))
    AguaLPendingLevelParam.find_code AguaLPendingLevelParam.push_code
    AguaLPendingLevelParam.intern_code Call)
    as (Back & h & Reply & next & E & Build & After & Tree).
  split; [exact Back|]. exists h. split; [exact Reply|].
  exists next. split; [exact (conj Build After)|]. split; [exact E|].
  eexists. exact Tree.
Qed.

Lemma succ_value g k s a vs t :
  Ready g (heap s) -> Has g a ->
  invoke P (exec P k) "intern_succ" [a] s = Ok (vs,t) ->
  locals t = locals s /\ exists h, vs = [h] /\ Result g (heap t) h.
Proof.
  intros [Built Stores] [tra Da] Call.
  destruct (succ_invoke_full word (@Some word) g P k
    "intern_succ" "succ_find" "succ_push" (W 67108864) (W 2214592512)
    s a tra (levelScratchOpen g) vs t
    Stores Built (level_stores_observed _ _ Stores) Da
    ltac:(split;reflexivity) (proj1 (proj2 Stores))
    AguaLPendingLevelSucc.find_code AguaLPendingLevelSucc.push_code
    AguaLPendingLevelSucc.intern_code Call)
    as (Back & h & Reply & next & E & Build & After & Tree).
  split; [exact Back|]. exists h. split; [exact Reply|].
  exists next. split; [exact (conj Build After)|]. split; [exact E|].
  eexists. exact Tree.
Qed.

Lemma max_value g k s a b vs t :
  Ready g (heap s) -> Has g a -> Has g b ->
  invoke P (exec P k) "intern_max" [a;b] s = Ok (vs,t) ->
  locals t = locals s /\ exists h, vs = [h] /\ Result g (heap t) h.
Proof.
  intros [Built Stores] [tra Da] [trb Db] Call.
  destruct (binary_invoke_full word (@Some word) g false P k
    "intern_max" "max_find" "max_push" (W 134217728) (W 2281701376)
    s a b tra trb (levelScratchOpen g) vs t
    Stores Built (level_stores_observed _ _ Stores) Da Db
    ltac:(split;reflexivity) (proj1 (proj2 (proj2 Stores)))
    AguaLPendingLevelMax.find_code AguaLPendingLevelMax.push_code
    AguaLPendingLevelMax.intern_code Call)
    as (Back & h & Reply & next & E & Build & After & Tree).
  split; [exact Back|]. exists h. split; [exact Reply|].
  exists next. split; [exact (conj Build After)|]. split; [exact E|].
  eexists. exact Tree.
Qed.

Lemma imax_value g k s a b vs t :
  Ready g (heap s) -> Has g a -> Has g b ->
  invoke P (exec P k) "intern_imax" [a;b] s = Ok (vs,t) ->
  locals t = locals s /\ exists h, vs = [h] /\ Result g (heap t) h.
Proof.
  intros [Built Stores] [tra Da] [trb Db] Call.
  destruct (binary_invoke_full word (@Some word) g true P k
    "intern_imax" "imax_find" "imax_push" (W 201326592) (W 2348810240)
    s a b tra trb (levelScratchOpen g) vs t
    Stores Built (level_stores_observed _ _ Stores) Da Db
    ltac:(split;reflexivity) (proj1 (proj2 (proj2 (proj2 Stores))))
    AguaLPendingLevelIMax.find_code AguaLPendingLevelIMax.push_code
    AguaLPendingLevelIMax.intern_code Call)
    as (Back & h & Reply & next & E & Build & After & Tree).
  split; [exact Back|]. exists h. split; [exact Reply|].
  exists next. split; [exact (conj Build After)|]. split; [exact E|].
  eexists. exact Tree.
Qed.

End AguaLPendingPinTrees.
Print Assumptions AguaLPendingPinTrees.visible AguaLPendingPinTrees.zero_value
  AguaLPendingPinTrees.param_value AguaLPendingPinTrees.succ_value
  AguaLPendingPinTrees.max_value AguaLPendingPinTrees.imax_value.
