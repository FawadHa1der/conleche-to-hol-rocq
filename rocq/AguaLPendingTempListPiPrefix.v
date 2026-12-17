(** Execute ordinary prefixes from a concrete loaded input.
    At an isolated interner or reset use its successful invocation
    contract. Reaching the pl_arm wrapper requires no completed
    enclosing function or complete run. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLBceLoads AguaLBceState AguaLInlineBody
  AguaLArenaLevelStores AguaLPendingLqPath AguaLPendingSliceTrace AguaLPendingSliceHandoff
  AguaLPendingLevelLeaves AguaLPendingTempListPiStore AguaLPendingTempListPiTables
  AguaLPendingTempListPiInitial AguaLPendingTempListPiMerge AguaLPendingTempListPiFrame
  AguaLPendingTempListPiUpdate AguaLPendingTempListPiCode AguaLPendingTempListPiArm
  AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLBceLoads AguaLBceState
  AguaLArenaLevelStores AguaLPendingLqPath AguaLPendingSliceTrace AguaLPendingSliceHandoff
  AguaLPendingLevelLeaves AguaLPendingTempListPiStore AguaLPendingTempListPiTables
  AguaLPendingTempListPiCode.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingTempListPiPrefix.
Local Notation P := AguaCheckerSourceProgram.
Local Opaque AguaCheckerSourceProgram W U.
Section Actual.
Variables input pins : list X64Words.byte.
Variable fuel : nat.
Local Notation At := (site fuel (loaded input pins)).
Definition Prefix n :=
  forall c owner s r t, safe c = true ->
    At owner n c s -> Live (heap s) -> exec P n c s = Ok (r,t) -> Live (heap t).
Lemma call k owner outputs f args s values replies t :
  Prefix k -> dispatch f args = true ->
  At owner (Datatypes.S k) (Call outputs f args) s ->
  evalArgs args s = Ok values ->
  invoke P (exec P k) f values s = Ok (replies,t) ->
  Live (heap s) -> Live (heap t).
Proof.
  intros IH Select Path Args Run Good.
  unfold dispatch in Select.
  apply orb_true_iff in Select as [First|Intern].
  - apply orb_true_iff in First as [NormalCall|Reset].
    + apply negb_true_iff in NormalCall.
      unfold invoke in Run. destruct (lookup P f) as [fd|] eqn:Lookup;[|discriminate].
      destruct (bind_ok Run) as [[r u] [Body Final]]. injection Final as Values End. subst t.
      pose proof (@Descend _ _ _ _ _ _ _ _ _ _ _ _ Path Args Lookup) as Entry.
      exact (IH (body fd) f _ _ _ (ordinary_site _ _ _ _ _ _ Entry NormalCall) Entry Good Body).
    + apply andb_true_iff in Reset as [Name Count].
      apply String.eqb_eq in Name. subst f.
      rewrite <- (@AguaLInlineBody.eval_args_length args s values Args) in Count.
      destruct values as [|v [|extra rest]];try discriminate Count.
      exact (AguaLPendingTempListPiMerge.reset _ _ _ _ _ Run Good).
  - apply existsb_exists in Intern as [g [_ Test]].
    apply andb_true_iff in Test as [Name Size]. apply String.eqb_eq in Name. subst f.
    apply Nat.eqb_eq in Size.
    rewrite <- (@AguaLInlineBody.eval_args_length args s values Args) in Size.
    exact (AguaLPendingTempListPiUpdate.update g _ _ _ _ _ Size Run Good).
Qed.
Lemma next k : Prefix k -> Prefix (Datatypes.S k).
Proof.
  intros IH c. induction c as
    [|x e|a j e|a j e|c IHc d IHd|b c IHc d IHd|b c IHc|
     |es|xs f args|e|g e|a tier j e|dest di source si n|dest di source si n|
     x source j e classes|a tier j e];
    intros owner s r t Safe Path Good Run;
    cbn [safe] in Safe;
    try match type of Run with
    | exec _ _ ?code _ = _ => exact (AguaLPendingTempListPiFrame.preserve k code s r t Safe Run Good)
    end.
  - exact (AguaLPendingTempListPiFrame.store k a j e s r t Safe Run Good).
  - apply andb_true_iff in Safe as [A B]. rewrite exec_unroll in Run. cbn [step] in Run.
    destruct (bind_ok Run) as [[flag mid] [One Rest]].
    assert (After : Live (heap mid)).
    { apply (IHc owner s flag mid A (@First _ _ _ _ _ _ _ _ _ Path) Good).
      rewrite exec_unroll. exact One. }
    destruct flag.
    + apply (IHd owner mid r t B (@Second _ _ _ _ _ _ _ _ _ _ Path One) After).
      rewrite exec_unroll. exact Rest.
    + injection Rest as Signal Last. subst t. exact After.
    + injection Rest as Signal Last. subst t. exact After.
  - apply andb_true_iff in Safe as [A B]. rewrite exec_unroll in Run. cbn [step] in Run.
    destruct (bind_ok Run) as [value [Condition Result]].
    pose proof (@Branch _ _ _ _ _ _ _ _ _ _ _ Path Condition) as Chosen.
    destruct value.
    + apply (IHc owner s r t A Chosen Good). rewrite exec_unroll. exact Result.
    + apply (IHd owner s r t B Chosen Good). rewrite exec_unroll. exact Result.
  - rewrite exec_unroll in Run. cbn [step] in Run.
    destruct (bind_ok Run) as [value [Condition Result]]. destruct value.
    + destruct (bind_ok Result) as [[flag mid] [Body Rest]].
      assert (After : Live (heap mid)).
      { apply (IHc owner s flag mid Safe (@LoopBody _ _ _ _ _ _ _ _ _ Path Condition) Good).
        rewrite exec_unroll. exact Body. }
      destruct flag.
      * exact (IH (While b c) owner mid r t Safe
          (@Iterate _ _ _ _ _ _ _ _ _ _ Path Condition Body) After Rest).
      * injection Rest as Signal Last. subst t. exact After.
      * injection Rest as Signal Last. subst t. exact After.
    + injection Result as Signal Last. subst t. exact Good.
  - rewrite exec_unroll in Run. cbn [step] in Run.
    destruct (bind_ok Run) as [values [Args Rest]].
    destruct (bind_ok Rest) as [[replies mid] [Call Result]].
    injection Result as Signal Last. subst t. rewrite setLocs_heap.
    exact (call _ _ _ _ _ _ _ _ _ IH Safe Path Args Call Good).
Qed.
Lemma sound k : Prefix k.
Proof.
  induction k as [|k IH]; [intros c name s r t _ _ _ Run;discriminate|exact (next k IH)].
Qed.
Lemma reached owner k c s :
  At owner k c s -> isolated owner = false -> Live (heap s).
Proof.
  intro Path. unfold site in Path. induction Path as
    [fd Lookup
    |owner k c d s Parent IH
    |owner k c d s mid Parent IH PrefixRun
    |owner k test c d s b Parent IH Test
    |owner k test c s Parent IH Test
    |owner k test c s mid Parent IH Test PrefixRun
    |owner k outputs name args s values fd Parent IH Args Lookup]; intro Main.
  - exact (AguaLPendingTempListPiInitial.live input pins).
  - exact (IH Main).
  - pose proof (@First _ _ _ _ _ _ _ _ _ Parent) as Start.
    exact (sound (Datatypes.S k) c owner s Normal mid (ordinary_site _ _ _ _ _ _ Start Main)
      Start (IH Main) PrefixRun).
  - exact (IH Main).
  - exact (IH Main).
  - pose proof (@LoopBody _ _ _ _ _ _ _ _ _ Parent Test) as Start.
    exact (sound (Datatypes.S k) c owner s Normal mid (ordinary_site _ _ _ _ _ _ Start Main)
      Start (IH Main) PrefixRun).
  - exact (IH (parent _ _ _ _ _ _ _ _ Parent Main)).
Qed.
Theorem present owner k c s : At owner k c s -> isolated owner = false ->
  exists g, LevelStores g (heap s).
Proof.
  intros Path Open. exact (AguaLPendingTempListPiMerge.graph _ (reached _ _ _ _ Path Open)).
Qed.
Theorem tables : AguaLPendingTempListPiArm.Tables fuel (loaded input pins).
Proof.
  intros f k es s xs vs t Path Args Run.
  exact (reached _ _ _ _ Path eq_refl f).
Qed.
End Actual.
End AguaLPendingTempListPiPrefix.
Print Assumptions AguaLPendingTempListPiPrefix.reached
  AguaLPendingTempListPiPrefix.present AguaLPendingTempListPiPrefix.tables.
