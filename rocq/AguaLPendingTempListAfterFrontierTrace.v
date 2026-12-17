(** Induct over successful prefixes of the loaded check_a run. An
    incomplete enclosing function or a later error is immaterial. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLAbiLayout AguaLBceLoads AguaLBceState
  AguaLPendingLqPath AguaLPendingSliceRows AguaLPendingSliceTrace AguaLPendingSliceHandoff
  AguaLPendingSliceCapacity AguaLPendingTempListAfterFrontier
  AguaLPendingTempListAfterFrontierMove AguaLPendingTempListAfterFrontierInsert
  AguaLPendingTempListAfterFrontierShape AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLAbiLayout AguaLBceLoads AguaLBceState
  AguaLPendingLqPath AguaLPendingSliceRows AguaLPendingSliceTrace AguaLPendingSliceHandoff
  AguaLPendingTempListAfterFrontier AguaLPendingTempListAfterFrontierInsert
  AguaLPendingTempListAfterFrontierShape.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingTempListAfterFrontierTrace.
Local Notation P := AguaCheckerSourceProgram.
Local Notation reset := AguaLPendingSliceCapacity.isolated.
Local Opaque AguaCheckerSourceProgram abiFuelM W U.
Section Actual.
Variables input pins : list X64Words.byte.
Variable final : mem.
Variable Insert : Publishes input pins final.
Local Notation At := (site abiFuelM (loaded input pins)).
Definition Sound n :=
  forall c owner s r t, reset owner = false -> safe owner c = true ->
    At owner n c s -> Valid final (heap s) ->
    exec P n c s = Ok (r,t) -> Valid final (heap t).
Lemma call k owner outputs f args s values replies t :
  Sound k -> reset owner = false -> action owner f args = true ->
  At owner (Datatypes.S k) (Call outputs f args) s ->
  evalArgs args s = Ok values ->
  invoke P (exec P k) f values s = Ok (replies,t) ->
  Valid final (heap s) -> Valid final (heap t).
Proof.
  intros IH Main Select Path Args Run Good.
  destruct (ordinary f) eqn:Chosen.
  - destruct (reset f) eqn:Iso.
    + exact (AguaLPendingTempListAfterFrontierMove.specialized input pins final
        _ _ _ _ _ _ _ _ _ Main Iso Path Args Run Good).
    + unfold invoke in Run. destruct (lookup P f) as [fd|] eqn:Lookup;[|discriminate].
      destruct (bind_ok Run) as [[r u] [Body Last]]. injection Last as Values End. subst t.
      exact (IH (body fd) f _ _ _ Iso
        (AguaLPendingSliceTrace.closed _ AguaLPendingSliceTrace.checked _ _ Chosen Lookup)
        (@Descend _ _ _ _ _ _ _ _ _ _ _ _ Path Args Lookup) Good Body).
  - exact (special input pins final _ _ _ _ _ _ _ _ _ Insert Select Chosen Path Args Run Good).
Qed.
Lemma next k : Sound k -> Sound (Datatypes.S k).
Proof.
  intros IH c. induction c as
    [|x e|a j e|a j e|c IHc d IHd|b c IHc d IHd|b c IHc|
     |es|xs f args|e|g e|a tier j e|dest di source si n|dest di source si n|
     x source j e classes|a tier j e];
    intros owner s r t Main Safe Path Good Run;
    pose proof (AguaLPendingSliceCapacity.outside input pins _ _ _ _ Path Main) as Code;
    cbn [safe] in Safe;
    try match type of Run with
    | exec _ _ ?code _ = _ => exact (preserve _ _ _
        (standard k code s r t Safe Run)
        (AguaLPendingTempListAfterFrontierMove.plain k code s r t Code Run) Good)
    end.
  - exact (preserve _ _ _ (standard k (St64 a j e) s r t Safe Run)
      (AguaLPendingTempListAfterFrontierMove.commit input pins owner k a j e s r t Code Path Run Main) Good).
  - apply andb_true_iff in Safe as [A B]. rewrite exec_unroll in Run. cbn [step] in Run.
    destruct (bind_ok Run) as [[flag mid] [One Rest]].
    assert (After : Valid final (heap mid)).
    { apply (IHc owner s flag mid Main A (@First _ _ _ _ _ _ _ _ _ Path) Good).
      rewrite exec_unroll. exact One. }
    destruct flag.
    + apply (IHd owner mid r t Main B (@Second _ _ _ _ _ _ _ _ _ _ Path One) After).
      rewrite exec_unroll. exact Rest.
    + injection Rest as Signal Last. subst t. exact After.
    + injection Rest as Signal Last. subst t. exact After.
  - apply andb_true_iff in Safe as [A B]. rewrite exec_unroll in Run. cbn [step] in Run.
    destruct (bind_ok Run) as [value [Condition Result]].
    pose proof (@Branch _ _ _ _ _ _ _ _ _ _ _ Path Condition) as Chosen.
    destruct value.
    + apply (IHc owner s r t Main A Chosen Good). rewrite exec_unroll. exact Result.
    + apply (IHd owner s r t Main B Chosen Good). rewrite exec_unroll. exact Result.
  - rewrite exec_unroll in Run. cbn [step] in Run.
    destruct (bind_ok Run) as [value [Condition Result]]. destruct value.
    + destruct (bind_ok Result) as [[flag mid] [Body Rest]].
      assert (After : Valid final (heap mid)).
      { apply (IHc owner s flag mid Main Safe (@LoopBody _ _ _ _ _ _ _ _ _ Path Condition) Good).
        rewrite exec_unroll. exact Body. }
      destruct flag.
      * exact (IH (While b c) owner mid r t Main Safe
          (@Iterate _ _ _ _ _ _ _ _ _ _ Path Condition Body) After Rest).
      * injection Rest as Signal Last. subst t. exact After.
      * injection Rest as Signal Last. subst t. exact After.
    + injection Result as Signal Last. subst t. exact Good.
  - rewrite exec_unroll in Run. cbn [step] in Run.
    destruct (bind_ok Run) as [values [Args Rest]].
    destruct (bind_ok Rest) as [[replies mid] [Call Result]].
    injection Result as Signal Last. subst t. rewrite setLocs_heap.
    exact (call _ _ _ _ _ _ _ _ _ IH Main Safe Path Args Call Good).
Qed.
Lemma sound k : Sound k.
Proof.
  induction k as [|k IH]; [intros c name s r t _ _ _ _ Run;discriminate|exact (next k IH)].
Qed.
Theorem reached owner k c s :
  At owner k c s -> isolated owner = false -> Valid final (heap s).
Proof.
  intro Path. unfold site in Path. induction Path as
    [fd Lookup
    |owner k c d s Parent IH
    |owner k c d s mid Parent IH PrefixRun
    |owner k test c d s b Parent IH Test
    |owner k test c s Parent IH Test
    |owner k test c s mid Parent IH Test PrefixRun
    |owner k outputs name args s values fd Parent IH Args Lookup]; intro Main.
  - exact (AguaLPendingTempListAfterFrontier.initial input pins final).
  - exact (IH Main).
  - pose proof (@First _ _ _ _ _ _ _ _ _ Parent) as Start.
    exact (sound (Datatypes.S k) c owner s Normal mid (open_site _ Main)
      (ordinary_site _ _ _ _ _ _ Start Main) Start (IH Main) PrefixRun).
  - exact (IH Main).
  - exact (IH Main).
  - pose proof (@LoopBody _ _ _ _ _ _ _ _ _ Parent Test) as Start.
    exact (sound (Datatypes.S k) c owner s Normal mid (open_site _ Main)
      (ordinary_site _ _ _ _ _ _ Start Main) Start (IH Main) PrefixRun).
  - exact (IH (parent _ _ _ _ _ _ _ _ Parent Main)).
Qed.
End Actual.
End AguaLPendingTempListAfterFrontierTrace.
Print Assumptions AguaLPendingTempListAfterFrontierTrace.sound
  AguaLPendingTempListAfterFrontierTrace.reached.
