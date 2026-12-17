(** The two-word reply of a successful ls_node describes an actual
    guarded CLevels row. A width bound over its physical pool slice
    suffices for every successful lp_lookup payload read. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads
  AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaPool
  AguaLArenaPoolReadback AguaLArenaUniverseListPhysical AguaLFrontIdGet
  AguaLReadOnlyCalls AguaLPendingExprRows AguaLPendingTempHandles AguaLPendingTempLookup
  AguaCheckerSourcePart029 AguaCheckerSourceProgram.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads
  AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaPool
  AguaLArenaPoolReadback AguaLArenaUniverseListPhysical AguaLFrontIdGet
  AguaLReadOnlyCalls AguaLPendingTempHandles.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingTempListRead.
Local Notation P := AguaCheckerSourceProgram.
Module E := AguaLPendingExprRows.
Module V := AguaLPendingTempLookup.
Definition Lists m := forall u i,
  U u < 2 -> (u = W 0 \/ readWord m (tier0 1) (W 1) <> W 0) ->
  U i < U (count (constructorSchema CLevels) m u) -> Forall Low (universeListRecord m u i).
Definition test := Compare Ule (Ld64 1 (Binary BAdd (Const (W 40)) (Var 1))) (Var 2).
Definition ra i := mul i (W 3).
Definition fields := Return
  [Ld64T 39 (Var 1) (Binary BMul (Var 2) (Const (W 3)));
   Ld64T 39 (Var 1) (Binary BAdd (Binary BMul (Var 2) (Const (W 3))) (Const (W 1)))].
Lemma code : lookup P "ls_node" = Some AguaCheckerSourceFn0957.
Proof. reflexivity. Qed.
Lemma closed : ReadOnlyClosed (String.eqb "ls_node") P.
Proof. apply read_only_program_closed. vm_compute. reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram W U add mul ld64 exec invoke.
Lemma vector m base n : Forall Low (poolWords m base n) -> V.Span m base n.
Proof.
  unfold poolWords. change (W 0) with (W (Z.of_nat 0)). rewrite pool_words_sequence.
  intros Words j x Inside Load.
  assert (Same : poolRead m (add base (W j)) = x) by exact (front_id_ld64 _ _ _ _ Load).
  apply (proj1 (Forall_forall _ _) Words x). apply in_map_iff. exists (Z.to_nat j).
  split;[rewrite Z2Nat.id by lia;exact Same|apply in_seq;lia].
Qed.
Lemma row m h i :
  Lists m -> evalC (E.Closed 0) (State m (localsInit [E.Tier h])) = Ok false ->
  evalC test (State m (localsInit [h;E.Tier h;i])) = Ok false ->
  V.Span m (readWord m (tierA 39 (E.Tier h)) (ra i))
    (readWord m (tierA 39 (E.Tier h)) (add (ra i) (W 1))).
Proof.
  intros Rows Open Count.
  cbn [test evalC evalCmp evalE evalBin bind locals localsInit nth heap] in Count.
  destruct (ld64 m (tier0 1) (add (W 40) (E.Tier h))) as [n|err] eqn:Size;
    cbn [bind] in Count;[|discriminate].
  injection Count as Bound.
  assert (Below : U i < U (count (constructorSchema CLevels) m (E.Tier h))).
  { change (U i < U (readWord m (tier0 1) (add (W 40) (E.Tier h)))).
    rewrite (front_id_ld64 _ _ _ _ Size). exact (proj1 (Z.leb_gt _ _) Bound). }
  pose proof (Rows _ _ (E.small h) (E.active _ _ Open) Below) as All.
  unfold universeListRecord,field,address in All. rewrite add_zero in All. exact (vector _ _ _ All).
Qed.
Lemma returned k s r t :
  step P (exec P k) fields s = Ok (r,t) ->
  retVal r = [readWord (heap s) (tierA 39 (locals s 1)) (ra (locals s 2));
    readWord (heap s) (tierA 39 (locals s 1)) (add (ra (locals s 2)) (W 1))].
Proof.
  cbn [fields step evalArgs evalE evalBin bind]. unfold ra.
  destruct (ld64 (heap s) (tierA 39 (locals s 1)) (mul (locals s 2) (W 3)))
    as [a|e] eqn:First;cbn [bind];[|discriminate].
  destruct (ld64 (heap s) (tierA 39 (locals s 1)) (add (mul (locals s 2) (W 3)) (W 1)))
    as [b|e] eqn:Second;cbn [bind];[|discriminate].
  intro Run. injection Run as Flag Last. subst r.
  rewrite (front_id_ld64 _ _ _ _ First),(front_id_ld64 _ _ _ _ Second). reflexivity.
Qed.
Theorem read k s h vs t :
  Lists (heap s) -> invoke P (exec P k) "ls_node" [h] s = Ok (vs,t) ->
  t = s /\ V.Span (heap s) (hd (W 0) vs) (hd (W 0) (tl vs)).
Proof.
  intros Rows Run. split.
  { exact (read_only_call _ P k "ls_node" [h] s vs t closed eq_refl Run). }
  destruct (@invoke_body _ _ _ _ _ _ _ _ code Run) as (r & u & Body & Values & _).
  subst vs. destruct k as [|k];[rewrite exec_zero in Body;discriminate|].
  rewrite exec_unroll in Body. cbn [body AguaCheckerSourceFn0957] in Body.
  destruct (E.guard _ _ _ _ _ _ Body) as [_ A].
  destruct (E.assign _ _ _ _ _ _ _ A) as (v & Tier & B).
  change (Ok (E.Tier h) = Ok v) in Tier. injection Tier as Eq. subst v.
  destruct (E.assign _ _ _ _ _ _ _ B) as (i & _ & C).
  destruct (E.guard _ _ _ _ _ _ C) as [Open D].
  destruct (E.guard _ _ _ _ _ _ D) as [Count Return].
  rewrite (returned _ _ _ _ Return). exact (row (heap s) h i Rows Open Count).
Qed.
End AguaLPendingTempListRead.
Print Assumptions AguaLPendingTempListRead.read.
