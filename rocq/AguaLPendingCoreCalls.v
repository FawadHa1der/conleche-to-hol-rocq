(** Reduce the three *_core wrappers to original checker calls with
    mode word zero. The successful sort check additionally identifies
    the physical sort and its exact universe, using the post-whnf heap. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From ConLeche Require Import AguaLPendingInvariantFrames
  Syntax BlockInstall CachedState CachedCoreCalls
  CachedExecutable CachedBinderInference CachedIndexedValues
  X64Words X64CompilerBin AguaL AguaLStage AguaLArenaPromotionList AguaLEnvPromoteCv
  AguaLArenaNameLevelInvariant AguaLArenaUniverseListPhysical AguaLArenaExprObservation
  AguaLArenaLevelStores AguaLIwResetGraph AguaLIwResetMeaning
  AguaLIwReset AguaCheckerIwReset AguaLFrontIdGet AguaLArenaMemory
  AguaLArenaLevelColumnCode AguaLArenaHandleTagTable AguaLArenaExprGraph
  AguaLArenaExprPhysical AguaLArenaExprViewProjection AguaLArenaExprMemoryReadback
  AguaLArenaFullExprMemory AguaLArenaExprSyntax AguaLArenaLevelSyntax
  AguaLArenaNameMemorySyntax AguaLFrontLevelMeaning AguaLFrontDeclRowMeaning
  AguaLFrontUtf8Syntax AguaLEnvRec AguaLPendingDecode AguaLPendingValueCalls
  AguaLPendingWorker AguaCheckerSourceData AguaCheckerSourceProgram
  AguaCheckerSourcePart014 AguaCheckerSourcePart024 AguaCheckerSourcePart026.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage
  AguaLArenaNameLevelInvariant AguaLArenaUniverseListPhysical AguaLArenaExprObservation
  AguaLArenaLevelStores AguaLArenaPromotionList AguaLEnvPromoteCv AguaLIwReset AguaLFrontIdGet
  AguaLArenaMemory AguaLArenaLevelColumnCode AguaLArenaHandleTagTable
  AguaLArenaExprGraph AguaLArenaExprPhysical AguaLArenaExprViewProjection
  AguaLArenaExprMemoryReadback AguaLArenaFullExprMemory AguaLArenaExprSyntax
  AguaLArenaLevelSyntax AguaLArenaNameMemorySyntax AguaLFrontLevelMeaning
  AguaLFrontDeclRowMeaning AguaLFrontUtf8Syntax AguaLEnvRec AguaLPendingDecode
  AguaLPendingValueCalls AguaLPendingWorker.
Open Scope string_scope.
Open Scope nat_scope.
Unset Implicit Arguments.
Module AguaLPendingCoreCalls.

Definition wrap3 name :=
  FunDecl 3 4 (Seq (Call [3] name [Const (W 0);Var 0;Var 1;Var 2]) (Return [Var 3])).
Lemma infer_code : lookup AguaCheckerSourceProgram "infer_type_core" = Some (wrap3 "infer").
Proof. reflexivity. Qed.
Lemma sort_code : lookup AguaCheckerSourceProgram "ensure_sort_core" = Some (wrap3 "ensure_sort").
Proof. reflexivity. Qed.
Lemma equal_code : lookup AguaCheckerSourceProgram "is_def_eq_core" = Some AguaCheckerSourceFn0858.
Proof. reflexivity. Qed.
Lemma sort_body : lookup AguaCheckerSourceProgram "ensure_sort" = Some AguaCheckerSourceFn0449.
Proof. reflexivity. Qed.
Lemma tag_table : AguaCheckerSourceData0000 = arenaTagTable.
Proof. reflexivity. Qed.

Lemma tag_loaded h tag :
  ldc arenaTagTable (handleTagSelector h) = Ok tag ->
  handleTagWord arenaTagTable h = tag.
Proof.
  unfold handleTagWord, getD, ldc, mapResult, checked.
  destruct (getZ arenaTagTable (U (handleTagSelector h))) as [b|]; cbn [bind];
    intro Value; [injection Value as Same; exact Same|discriminate].
Qed.

Local Opaque AguaCheckerSourceProgram invoke run U W add ld64 ldc X64Words.eqb
  CachedExecutable.core CachedIndexedValues.theoremGuards.

Local Ltac reduce_body H :=
  cbn [step evalC evalCmp evalE evalArgs bind setLocs setLoc heap locals
    localsInit Nat.eqb nth hd tl negb] in H.

Lemma reset k m replies next :
  run AguaCheckerSourceProgram k "iw_reset" [] m = Ok (replies,next) ->
  replies = [] /\ next = iwResetMemory m /\ bound (W 200) (words m (tier0 1)) = true.
Proof.
  intro Call.
  destruct (checker_iw_reset _ _ _ _ (from_run _ _ _ _ _ _ Call)) as (Values & After & Room).
  apply (f_equal heap) in After. exact (conj Values (conj After Room)).
Qed.

Lemma three name inner k v w m replies next :
  lookup AguaCheckerSourceProgram name = Some (wrap3 inner) ->
  run AguaCheckerSourceProgram k name [v;W 0;w] m = Ok (replies,next) ->
  exists n answers, k = Datatypes.S n /\
    run AguaCheckerSourceProgram n inner [W 0;v;W 0;w] m = Ok (answers,next) /\
    replies = [head_word answers].
Proof.
  intros Lookup Call.
  destruct (@invoke_body _ _ _ _ _ _ _ _ Lookup (from_run _ _ _ _ _ _ Call))
    as (sig & last & Body & Values & Final).
  destruct k as [|n]; [discriminate|]. rewrite exec_unroll in Body.
  cbn [body wrap3] in Body. reduce_body Body. rewrite invoke_from_run in Body. cbn [heap] in Body.
  destruct (run AguaCheckerSourceProgram n inner [W 0;v;W 0;w] m) as [[answers after]|err]
    eqn:Inner; reduce_body Body; [|discriminate].
  injection Body as Signal Last. subst sig last replies.
  change (State next (localsInit []) = State after (localsInit [])) in Final.
  injection Final as Same. subst next.
  exists n,answers. exact (conj eq_refl (conj Inner eq_refl)).
Qed.

Lemma equal k v w ty m replies next :
  run AguaCheckerSourceProgram k "is_def_eq_core" [v;W 0;w;ty] m = Ok (replies,next) ->
  exists n answers, k = Datatypes.S n /\
    run AguaCheckerSourceProgram n "defeq" [W 0;v;W 0;w;ty] m = Ok (answers,next) /\
    replies = [head_word answers].
Proof.
  intro Call.
  destruct (@invoke_body _ _ _ _ _ _ _ _ equal_code (from_run _ _ _ _ _ _ Call))
    as (sig & last & Body & Values & Final).
  destruct k as [|n]; [discriminate|]. rewrite exec_unroll in Body.
  cbn [body AguaCheckerSourceFn0858] in Body. reduce_body Body.
  rewrite invoke_from_run in Body. cbn [heap] in Body.
  destruct (run AguaCheckerSourceProgram n "defeq" [W 0;v;W 0;w;ty] m) as [[answers after]|err]
    eqn:Inner; reduce_body Body; [|discriminate].
  injection Body as Signal Last. subst sig last replies.
  change (State next (localsInit []) = State after (localsInit [])) in Final.
  injection Final as Same. subst next.
  exists n,answers. exact (conj eq_refl (conj Inner eq_refl)).
Qed.

Definition payload m h := readWord m (tierA 16 (handleTierWord h)) (handleIndexWord h).

Lemma sort_read k v w m replies next :
  run AguaCheckerSourceProgram k "ensure_sort" [W 0;v;W 0;w] m = Ok (replies,next) ->
  exists n answers, k = Datatypes.S n /\
    run AguaCheckerSourceProgram n "whnf" [W 0;v;W 0;w] m = Ok (answers,next) /\
    handleTagWord arenaTagTable (head_word answers) = W 2 /\
    replies = [payload next (head_word answers)].
Proof.
  intro Call.
  destruct (@invoke_body _ _ _ _ _ _ _ _ sort_body (from_run _ _ _ _ _ _ Call))
    as (sig & last & Body & Values & Final).
  destruct k as [|n]; [discriminate|]. rewrite exec_unroll in Body.
  cbn [body AguaCheckerSourceFn0449] in Body. reduce_body Body.
  rewrite invoke_from_run in Body. cbn [heap] in Body.
  destruct (run AguaCheckerSourceProgram n "whnf" [W 0;v;W 0;w] m) as [[answers after]|err]
    eqn:Whnf; reduce_body Body; [|discriminate].
  rewrite tag_table in Body.
  change (evalBin BAnd (evalBin BShr (hd (W 0) answers) (W 26)) (W 31))
    with (handleTagSelector (head_word answers)) in Body.
  destruct (ldc arenaTagTable (handleTagSelector (head_word answers))) as [tag|err]
    eqn:Read; reduce_body Body; [|discriminate].
  destruct (X64Words.eqb tag (W 2)) eqn:Tag; reduce_body Body; [|discriminate].
  apply X64Words.eqb_spec in Tag.
  pose proof (eq_trans (tag_loaded _ _ Read) Tag) as IsSort.
  change (evalBin BAnd (evalBin BShr (hd (W 0) answers) (W 31)) (W 1))
    with (handleTierWord (head_word answers)) in Body.
  change (evalBin BAnd (hd (W 0) answers) (W 1140850687))
    with (handleIndexWord (head_word answers)) in Body.
  destruct (X64Words.eqb (handleTierWord (head_word answers)) (W 0)); reduce_body Body.
  2: destruct (ld64 after (tier0 1) (W 1)) as [opened|err]; reduce_body Body; [|discriminate];
     destruct (X64Words.eqb opened (W 0)); reduce_body Body; [discriminate|].
  all: destruct (ld64 after (tier0 1) (evalBin BAdd (W 16) (handleTierWord (head_word answers))))
      as [count|err]; reduce_body Body; [|discriminate].
  all: destruct (Z.leb (U count) (U (handleIndexWord (head_word answers))));
       reduce_body Body; [discriminate|].
  all: destruct (ld64 after (tierA 16 (handleTierWord (head_word answers)))
      (handleIndexWord (head_word answers))) as [level|err] eqn:Load;
       reduce_body Body; [|discriminate].
  all: injection Body as Signal Last; subst sig last replies;
       change (State next (localsInit []) = State after (localsInit [])) in Final;
       injection Final as Same; subst next;
       exists n,answers; split; [reflexivity|]; split; [exact Whnf|]; split; [exact IsSort|];
       cbn [retVal]; unfold payload; rewrite (front_id_ld64 _ _ _ _ Load); reflexivity.
Qed.

(** The level graph can include newly allocated levels. It is witnessed
    by the actual heap at each step. *)
Definition PhysicalExpr m h e :=
  exists levels raw, LevelStores levels m /\ FullExpressionReadback levels m h raw /\
    decodeExpr raw = Some e.
Definition PhysicalLevel m h u :=
  exists levels, LevelStores levels m /\ FrontLevelMeaning levels m h u.

Lemma physical_sort m h e :
  PhysicalExpr m h e -> handleTagWord arenaTagTable h = W 2 ->
  exists u, e = ESort u /\ PhysicalLevel m (payload m h) u.
Proof.
  intros (levels & raw & Stores & (nf & lf & fuel & Read) & Decode) SortTag.
  unfold denoteFullMemoryExpr in Read.
  destruct fuel as [|fuel]; [discriminate|]. cbn [denoteMemoryExpr] in Read.
  destruct (physicalExprView m h) as [node|] eqn:View; [|discriminate].
  destruct (physical_expr_projection _ _ _ View) as [Tag Field].
  rewrite Tag in SortTag.
  destruct node as [i|i ty|u|n ls|f a|ty body|ty body|ty value body|lit|n i value];
    cbn [nodeTag NodePayload] in SortTag,Field;
    try solve [apply (f_equal U) in SortTag; rewrite !U_W in SortTag; discriminate SortTag].
  destruct (denoteSyntaxLevel (denoteMemorySyntaxName m nf) levels lf u)
    as [l|] eqn:Meaning; [|discriminate].
  cbn [option_map exprToSyntax] in Read. injection Read as Raw. subst raw.
  cbn [decodeExpr] in Decode. injection Decode as Rich. subst e.
  exists l. split; [reflexivity|]. exists levels. split; [exact Stores|].
  exists nf,lf. unfold payload. rewrite Field. exact Meaning.
Qed.

Lemma after_reset names levels lists graph m h raw e :
  NameLevelInvariant names levels m -> UniverseListsObserved lists m -> ExprObserved graph m ->
  FullExpressionReadback levels m h raw -> decodeExpr raw = Some e ->
  PhysicalExpr (iwResetMemory m) h e.
Proof.
  intros State Lists Graph Read Rich.
  exists levels,raw. split.
  - exact (invariant_levels _ _ _ (AguaLPendingInvariantFrames.reset _ _ _ State)).
  - split; [|exact Rich].
    exact (AguaLIwResetMeaning.expression _ _ _ _ _ _ _ (invariant_names _ _ _ State) Lists Graph Read).
Qed.

(** At the checker entry the actual mode is zero. All the residual
    simulations are at depth zero and at the fuel recorded in the
    original calls. The sort guard has been discharged. *)
Definition Inner R mode fe entry k v g group :=
  let r := CachedExecutable.core mode (view fe entry) in
  let Rel := Inv R PhysicalExpr entry group in
  (forall n m s w e replies next,
     k = Datatypes.S n -> Rel m s -> PhysicalExpr m w e ->
     run AguaCheckerSourceProgram n "infer" [W 0;v;W 0;w] m = Ok (replies,next) ->
     exists ty t, CachedCoreCalls.infer r 0 e s = BlockInstallation.ret (ty,t) /\
       Rel next t /\ PhysicalExpr next (head_word replies) ty) /\
  (forall n m s w e replies next,
     k = Datatypes.S (Datatypes.S n) -> Rel m s -> PhysicalExpr m w e ->
     run AguaCheckerSourceProgram n "whnf" [W 0;v;W 0;w] m = Ok (replies,next) ->
     exists ty t, CachedCoreCalls.whnf r 0 e s = BlockInstallation.ret (ty,t) /\
       Rel next t /\ PhysicalExpr next (head_word replies) ty) /\
  (forall m s w u next,
     vgKind group = Thm -> Rel m s -> PhysicalLevel m w u ->
     Guards k v g (value_word group) w m next ->
     CachedIndexedValues.theoremGuards (view fe entry) (header entry) (body_expr entry) u =
       BlockInstallation.ret tt /\ Rel next s) /\
  (forall n m s w e replies next,
     k = Datatypes.S n -> Rel m s -> PhysicalExpr m w e ->
     run AguaCheckerSourceProgram n "defeq" [W 0;v;W 0;w;type_word group] m =
       Ok (replies,next) -> head_word replies <> W 0 ->
     exists t, CachedCoreCalls.defeq r 0 e (cv_type (header entry)) s =
       BlockInstallation.ret (true,t)).

Theorem operations R mode fe entry k v g group :
  Inner R mode fe entry k v g group ->
  Simulates R PhysicalExpr PhysicalLevel mode fe entry k v g group.
Proof.
  unfold Inner, Simulates. cbv beta zeta.
  intros (Infer & Whnf & Guard & Equal). split.
  - intros m s w e replies next Related Word Call.
    destruct (three _ _ _ _ _ _ _ _ infer_code Call) as (n & answers & Fuel & Run & ->).
    exact (Infer _ _ _ _ _ _ _ Fuel Related Word Run).
  - split.
    + intros m s w e replies next Related Word Call.
      destruct (three _ _ _ _ _ _ _ _ sort_code Call) as (fuel & answers & Fuel & Run & ->).
      destruct (sort_read _ _ _ _ _ _ Run) as (n & values & More & Normalize & Tag & ->).
      subst fuel.
      destruct (Whnf _ _ _ _ _ _ _ Fuel Related Word Normalize) as
        (result & t & Pure & Framed & Meaning).
      destruct (physical_sort _ _ _ Meaning Tag) as (u & -> & LevelAt).
      exists u,t. split.
      * unfold CachedBinderInference.ensureSortI, CachedState.bindC. rewrite Pure. reflexivity.
      * exact (conj Framed LevelAt).
    + split; [exact Guard|].
      intros m s w e replies next Related Word Call Nonzero.
      destruct (equal _ _ _ _ _ _ _ Call) as (n & answers & Fuel & Run & Shape).
      rewrite Shape in Nonzero. exact (Equal _ _ _ _ _ _ _ Fuel Related Word Run Nonzero).
Qed.

Theorem services R mode fe entry pc k v g m :
  (bound (W 200) (words m (tier0 1)) = true ->
    Inv R PhysicalExpr entry (vg pc) (iwResetMemory m) CachedState.empty) ->
  Inner R mode fe entry k v g (vg pc) ->
  Services mode fe entry pc v g k m.
Proof.
  intros Start Ops. exists R,PhysicalExpr,PhysicalLevel. split.
  - intros replies next Run. destruct (reset _ _ _ _ Run) as (_ & -> & Bound).
    exact (Start Bound).
  - exact (operations _ _ _ _ _ _ _ _ Ops).
Qed.
End AguaLPendingCoreCalls.
Print Assumptions
  AguaLPendingCoreCalls.sort_read
  AguaLPendingCoreCalls.physical_sort
  AguaLPendingCoreCalls.after_reset
  AguaLPendingCoreCalls.services.
