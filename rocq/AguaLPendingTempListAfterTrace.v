(** Follow the actual loaded execution with the slice origin induction
    from AguaLPendingSliceTrace. The mark now depends on the current
    heap. Every interner preserves the pool, while successful stores
    are checked against the live rows that also occur at handoff. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat Arith.Wf_nat
  ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLProtectedArray AguaLInlineBody AguaLPendingLqPath AguaLArenaSchema
  AguaLPendingSliceRows AguaLPendingSliceIntern AguaLPendingSliceTrace
  AguaLPendingTempHandles AguaLPendingTempListFresh
  AguaLPendingTempListAfterCells AguaLPendingTempListAfterWrites AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLProtectedArray AguaLArenaSchema AguaLPendingLqPath
  AguaLPendingSliceRows AguaLPendingSliceIntern AguaLPendingSliceTrace
  AguaLPendingTempListAfterCells AguaLPendingTempListAfterWrites.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingTempListAfterTrace.
Local Notation P := AguaCheckerSourceProgram.

Definition isolated f := existsb (String.eqb f)
  ["intern_lit";"intern_lit_str";"intern_ls";"intern_nstr";
   "limbs_eq";"lit_find";"lit_find_str";"lit_hash";"lit_match";"lit_match_str";
   "lit_push";"lit_push_str";"ls_find";"ls_match";"ls_push";
   "nstr_find";"nstr_match";"nstr_push"].
Lemma arrays : ArrayClosed 0 isolated P.
Proof. apply array_program_closed. vm_compute. reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram.
Lemma before final k f xs s rs t : isolated f = true ->
  invoke P (exec P k) f xs s = Ok (rs,t) ->
  Valid final (heap s) -> Good (Mark final (heap t)) (heap s).
Proof.
  intros Closed Run. apply change_pool. apply stable.
  exact (call_array_preserved _ _ _ k _ _ _ _ _ arrays Closed Run (tier0 0) eq_refl).
Qed.

(** Restrict the remaining inputs to nonempty successful persistent
    misses. No assumption is needed for an existing row, a rejected
    push, or a descriptor absent from the handoff. *)
Definition Inserts fuel initial final :=
  forall owner k outputs args s replies t i o n,
    allowed owner "intern_ls" = true ->
    site fuel initial owner (Datatypes.S k) (Call outputs "intern_ls" args) s ->
    evalArgs args s = Ok [o;n] ->
    invoke P (exec P k) "intern_ls" [o;n] s = Ok (replies,t) ->
    Inserted k Ls (heap s) "ls_push" [] i o n ->
    Pick final Ls i o n -> Inside o n -> n <> W 0 ->
    AguaLPendingTempListFresh.Payload (heap s) o n.

Section Prefix.
Variable fuel : nat.
Variable initial final : mem.
Hypothesis Store : Stores fuel initial final.
Hypothesis Insert : Inserts fuel initial final.
Definition Sound n :=
  forall c owner s r t,
    accepted owner c = true ->
    site fuel initial owner n c s ->
    Valid final (heap s) ->
    exec P n c s = Ok (r,t) ->
    Valid final (heap t).

Lemma descend k owner outputs f args s values replies t :
  Sound k -> ordinary f = true ->
  site fuel initial owner (Datatypes.S k) (Call outputs f args) s ->
  evalArgs args s = Ok values ->
  invoke P (exec P k) f values s = Ok (replies,t) ->
  Valid final (heap s) -> Valid final (heap t).
Proof.
  intros IH Selected Path Args Call Good.
  unfold invoke in Call. destruct (lookup P f) as [fd|] eqn:Lookup; [|discriminate].
  destruct (bind_ok Call) as [[flag last] [Body Done]].
  injection Done as Replies Final. subst t.
  exact (IH (body fd) f _ _ _ (found _ AguaLPendingTempListAfterWrites.checked f fd Selected Lookup)
    (@Descend _ _ _ _ _ _ _ _ _ _ _ _ Path Args Lookup) Good Body).
Qed.

Lemma dispatch k owner outputs f args s values replies t :
  Sound k -> action owner f args = true ->
  site fuel initial owner (Datatypes.S k) (Call outputs f args) s ->
  evalArgs args s = Ok values ->
  invoke P (exec P k) f values s = Ok (replies,t) ->
  Valid final (heap s) -> Valid final (heap t).
Proof.
  intros IH Safe Path Args Run Live.
  unfold action in Safe. apply orb_true_iff in Safe as [Ordinary|Special].
  { exact (descend _ _ _ _ _ _ _ _ _ IH Ordinary Path Args Run Live). }
  apply andb_true_iff in Special as [Allowed Kind].
  rewrite <- (@AguaLInlineBody.eval_args_length args s values Args) in Kind.
  apply orb_true_iff in Kind as [Pairs|Names].
  - apply andb_true_iff in Pairs as [Kind Size].
    destruct values as [|o [|n [|extra rest]]]; try discriminate Size.
    apply orb_true_iff in Kind as [Lits|Lists].
    + apply orb_true_iff in Lits as [Plain|Str].
      * apply String.eqb_eq in Plain. subst f.
        refine (AguaLPendingSliceIntern.pair (Mark final (heap t)) Lit _ _ _ _ _ k o n s replies t
          internL eq_refl writerL Run _ (before final k "intern_lit" _ _ _ _ eq_refl Run Live)).
        intros i _ Bad. discriminate Bad.
      * apply String.eqb_eq in Str. subst f.
        refine (AguaLPendingSliceIntern.pair (Mark final (heap t)) Lit _ _ _ _ _ k o n s replies t
          internS eq_refl writerS Run _ (before final k "intern_lit_str" _ _ _ _ eq_refl Run Live)).
        intros i _ Bad. discriminate Bad.
    + apply String.eqb_eq in Lists. subst f.
      refine (AguaLPendingSliceIntern.pair (Mark final (heap t)) Ls _ _ _ _ _ k o n s replies t
        internU eq_refl writerU Run _ (before final k "intern_ls" _ _ _ _ eq_refl Run Live)).
      intros i New _ End Room.
      assert (Width : AguaLPendingTempListFresh.Payload (heap s) o n).
      { destruct (X64Words.eqb n (W 0)) eqn:Zero.
        - apply X64Words.eqb_spec in Zero. subst n. constructor.
        - exact (Insert _ _ _ _ _ _ _ _ _ _ Allowed Path Args Run New End Room
            (proj1 (X64Words.eqb_false _ _) Zero)). }
      apply (proj2 (payload (heap t) o n Room)). unfold AguaLPendingTempListFresh.Payload.
      rewrite (AguaLPendingTempListFresh.words_same (heap s) (heap t) o n
        (fun u => call_array_preserved _ _ _ k "intern_ls" _ _ _ _ arrays eq_refl Run (tierA 0 u) eq_refl)).
      exact Width.
  - apply andb_true_iff in Names as [Kind Size].
    destruct values as [|parent [|o [|n [|extra rest]]]]; try discriminate Size.
    apply String.eqb_eq in Kind. subst f.
    refine (AguaLPendingSliceIntern.named (Mark final (heap t)) k parent o n s replies t Run _
      (before final k "intern_nstr" _ _ _ _ eq_refl Run Live)).
    intros i _ Bad. discriminate Bad.
Qed.

Lemma next k :
  (forall j, (j < Datatypes.S k)%nat -> Sound j) ->
  Sound (Datatypes.S k).
Proof.
  intros IH c. induction c as
    [|x e|a j e|a j e|c IHc d IHd|b c IHc d IHd|b c IHc|
     |es|xs f args|e|g e|a tier j e|dest di source si n|dest di source si n|
     x source j e classes|a tier j e];
    intros owner s r t Safe Path Good Run;
    cbn [accepted] in Safe;
    try match type of Run with
    | exec _ _ ?code _ = _ => exact (AguaLPendingTempListAfterWrites.primitive fuel initial final Store k owner code s r t Safe Path Run Good)
    end;
    rewrite exec_unroll in Run.
  - apply andb_true_iff in Safe as [A B]. cbn [step] in Run.
    destruct (bind_ok Run) as [[flag mid] [Prefix Rest]].
    assert (After : Valid final (heap mid)).
    { apply (IHc owner s flag mid A (@First _ _ _ _ _ _ _ _ _ Path) Good).
      rewrite exec_unroll. exact Prefix. }
    destruct flag.
    + apply (IHd owner mid r t B (@Second _ _ _ _ _ _ _ _ _ _ Path Prefix) After).
      rewrite exec_unroll. exact Rest.
    + injection Rest as Signal Last. subst t. exact After.
    + injection Rest as Signal Last. subst t. exact After.
  - apply andb_true_iff in Safe as [A B]. cbn [step] in Run.
    destruct (bind_ok Run) as [value [Condition Result]].
    pose proof (@Branch _ _ _ _ _ _ _ _ _ _ _ Path Condition) as Chosen.
    destruct value.
    + apply (IHc owner s r t A Chosen Good). rewrite exec_unroll. exact Result.
    + apply (IHd owner s r t B Chosen Good). rewrite exec_unroll. exact Result.
  - cbn [step] in Run. destruct (bind_ok Run) as [value [Condition Result]].
    destruct value.
    + destruct (bind_ok Result) as [[flag mid] [Body Rest]].
      assert (After : Valid final (heap mid)).
      { apply (IHc owner s flag mid Safe (@LoopBody _ _ _ _ _ _ _ _ _ Path Condition) Good).
        rewrite exec_unroll. exact Body. }
      destruct flag.
      * exact (IH k ltac:(lia) (While b c) owner mid r t Safe
          (@Iterate _ _ _ _ _ _ _ _ _ _ Path Condition Body) After Rest).
      * injection Rest as Signal Last. subst t. exact After.
      * injection Rest as Signal Last. subst t. exact After.
    + injection Result as Signal Last. subst t. exact Good.
  - cbn [step] in Run.
    destruct (bind_ok Run) as [values [Args Rest]].
    destruct (bind_ok Rest) as [[replies mid] [Call Result]].
    injection Result as Signal Last. subst t. rewrite setLocs_heap.
    exact (dispatch _ _ _ _ _ _ _ _ _ (IH k ltac:(lia)) Safe Path Args Call Good).
Qed.

Lemma sound : forall k, Sound k.
Proof.
  intro k. induction k as [k IH] using lt_wf_ind.
  destruct k as [|j].
  - intros c name s r t _ _ _ Run. discriminate.
  - exact (next j IH).
Qed.

Theorem check_a first vs t : heap first = initial ->
  Valid final initial ->
  invoke P (exec P fuel) "check_a" [W 0] first = Ok (vs,t) ->
  Valid final (heap t).
Proof.
  intros Start Initial Run. unfold invoke in Run.
  destruct (lookup P "check_a") as [fd|] eqn:Lookup; [|discriminate].
  destruct (bind_ok Run) as [[r last] [Body Done]].
  injection Done as Values Final. subst t. rewrite Start in Body.
  exact (sound fuel (body fd) "check_a" _ _ _
    (found _ AguaLPendingTempListAfterWrites.checked "check_a" fd eq_refl Lookup)
    (@Begin "check_a" fuel [W 0] initial fd Lookup)
    Initial Body).
Qed.
End Prefix.
End AguaLPendingTempListAfterTrace.
Print Assumptions AguaLPendingTempListAfterTrace.dispatch
  AguaLPendingTempListAfterTrace.check_a.
