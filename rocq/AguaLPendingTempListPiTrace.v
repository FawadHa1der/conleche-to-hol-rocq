(** Induct across all successful check_a prefixes under the actual
    loaded heap. Calls within the interner and reset subgraphs are
    handled by their complete contracts on return to ordinary code. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLAbiLayout AguaLBceLoads AguaLBceState
  AguaLArenaPool AguaLPendingLqPath AguaLPendingSliceTrace AguaLPendingSliceHandoff
  AguaLPendingSliceCapacity AguaLPendingTempListAfterFrontierShape
  AguaLPendingTempListAfterWrites AguaLPendingTempListPiScratch
  AguaLPendingTempListPiAppend AguaLPendingTempListPiMove AguaLPendingTempListPiShape
  AguaLPendingTempListPiBoundary AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLAbiLayout AguaLBceLoads AguaLBceState
  AguaLArenaPool AguaLPendingLqPath AguaLPendingSliceTrace AguaLPendingSliceHandoff
  AguaLPendingTempListAfterFrontierShape AguaLPendingTempListPiScratch
  AguaLPendingTempListPiShape.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingTempListPiTrace.
Local Notation P := AguaCheckerSourceProgram.
Module E := AguaLPendingTempListPiBoundary.
Module B := AguaLPendingTempListPiMove.
Local Opaque AguaCheckerSourceProgram abiFuelM W U.
Section Actual.
Variables input pins : list X64Words.byte.
Variable M : Mark.
Hypothesis Keep : E.Frame M.
Hypothesis New : Fresh input pins M.
Local Notation At := (site abiFuelM (loaded input pins)).
Definition Steps := forall owner k c s r t i o n,
  AguaLPendingTempListAfterWrites.writes owner c = true ->
  At owner (Datatypes.S k) c s -> step P (exec P k) c s = Ok (r,t) ->
  poolTier (poolTop (heap s)) = W 1 -> B.Advance (heap s) (heap t) ->
  Pick (heap s) i o n -> M (heap s) i o n -> M (heap t) i o n.
Hypothesis Step : Steps.
Lemma atomic_step owner k c s r t :
  atomic owner c = true -> At owner (Datatypes.S k) c s ->
  exec P (Datatypes.S k) c s = Ok (r,t) -> B.Advance (heap s) (heap t) ->
  Valid M (heap s) -> Valid M (heap t).
Proof.
  intros Code Path Run Advance Before High i o n Row Nonempty.
  unfold atomic in Code. apply andb_true_iff in Code as [Plain Write].
  rewrite (proj1 Advance) in High. rewrite exec_unroll in Run.
  pose proof (AguaLPendingTempListPiAppend.same _ _ _ _ _ _ _ _ Plain Run Row) as Old.
  exact (Step _ _ _ _ _ _ _ _ _ Write Path Run High Advance Old
    (Before High i o n Old Nonempty)).
Qed.
Definition Sound n :=
  forall c owner s r t, isolated owner = false -> safe owner c = true ->
    At owner n c s -> Valid M (heap s) ->
    exec P n c s = Ok (r,t) -> Valid M (heap t).
Lemma call k owner outputs f args s values replies t :
  Sound k -> isolated owner = false -> dispatch owner f args = true ->
  At owner (Datatypes.S k) (Call outputs f args) s ->
  evalArgs args s = Ok values ->
  invoke P (exec P k) f values s = Ok (replies,t) ->
  Valid M (heap s) -> Valid M (heap t).
Proof.
  intros IH Main Select Path Args Run Good.
  destruct (isolated f) eqn:Iso.
  - exact (E.closed input pins M Keep New _ _ _ _ _ _ _ _ _ Main Iso Select Path Args Run Good).
  - unfold invoke in Run. destruct (lookup P f) as [fd|] eqn:Lookup;[|discriminate].
    destruct (bind_ok Run) as [[r u] [Body Last]]. injection Last as Values End. subst t.
    pose proof (@Descend _ _ _ _ _ _ _ _ _ _ _ _ Path Args Lookup) as Start.
    exact (IH (body fd) f _ _ _ Iso (ordinary_site _ _ _ _ _ _ Start Iso) Start Good Body).
Qed.
Lemma next k : Sound k -> Sound (Datatypes.S k).
Proof.
  intros IH c. induction c as
    [|x e|a j e|a j e|c IHc d IHd|b c IHc d IHd|b c IHc|
     |es|xs f args|e|g e|a tier j e|dest di source si n|dest di source si n|
     x source j e classes|a tier j e];
    intros owner s r t Main Safe Path Good Run;
    pose proof (open_site _ Main) as Outside;
    pose proof (AguaLPendingSliceCapacity.outside input pins _ _ _ _ Path Outside) as Code;
    cbn [safe] in Safe;
    try match type of Run with
    | exec _ _ ?code _ = _ => exact (atomic_step owner k code s r t Safe Path Run
        (B.simple k code s r t Code Run) Good)
    end.
  - exact (atomic_step owner k (St64 a j e) s r t Safe Path Run
      (B.commit input pins owner k a j e s r t Code Path Run Outside) Good).
  - apply andb_true_iff in Safe as [A B]. rewrite exec_unroll in Run. cbn [step] in Run.
    destruct (bind_ok Run) as [[flag mid] [One Rest]].
    assert (After : Valid M (heap mid)).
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
      assert (After : Valid M (heap mid)).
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
  At owner k c s -> isolated owner = false -> Valid M (heap s).
Proof.
  intro Path. unfold site in Path. induction Path as
    [fd Lookup
    |owner k c d s Parent IH
    |owner k c d s mid Parent IH PrefixRun
    |owner k test c d s b Parent IH Test
    |owner k test c s Parent IH Test
    |owner k test c s mid Parent IH Test PrefixRun
    |owner k outputs name args s values fd Parent IH Args Lookup]; intro Main.
  - exact (E.initial input pins M).
  - exact (IH Main).
  - pose proof (@First _ _ _ _ _ _ _ _ _ Parent) as Start.
    exact (sound (Datatypes.S k) c owner s Normal mid Main
      (ordinary_site _ _ _ _ _ _ Start Main) Start (IH Main) PrefixRun).
  - exact (IH Main).
  - exact (IH Main).
  - pose proof (@LoopBody _ _ _ _ _ _ _ _ _ Parent Test) as Start.
    exact (sound (Datatypes.S k) c owner s Normal mid Main
      (ordinary_site _ _ _ _ _ _ Start Main) Start (IH Main) PrefixRun).
  - exact (IH (parent _ _ _ _ _ _ _ _ Parent Main)).
Qed.
End Actual.
End AguaLPendingTempListPiTrace.
Print Assumptions AguaLPendingTempListPiTrace.reached.
