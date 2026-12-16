(** The parser call graph is a subset of the checked pin procedures.
    Generalize the root and the entry argument vector in the execution
    proof, retaining every path and initial heap at a push.
    Adapted from AguaLPendingPinLiteral and AguaLPendingGraphPins. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat Arith.Wf_nat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaPool
  AguaLArenaPoolPrefix AguaLPendingGraphState AguaLPendingPinResources AguaLPendingPinPool
  AguaLPendingLqPath AguaLFrontIdGet AguaLPendingPinEffects
  AguaLPendingPinLiteral AguaLPendingPinStack AguaLInlineBody AguaLPendingGraphPins
  AguaCheckerSourceProgram AguaCheckerSourcePart045.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaPool
  AguaLArenaPoolPrefix AguaLPendingGraphState AguaLPendingPinResources AguaLPendingPinPool
  AguaLPendingLqPath AguaLFrontIdGet AguaLPendingPinEffects.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingRomWalk.
Local Notation P := AguaCheckerSourceProgram.

Section Parser.
Variable root : string.
Variable actual : list word.
Definition site fuel initial := Reach root fuel actual initial.

Section Literal.
Definition Continue x fuel initial k :=
  forall outputs args s values replies t,
    site fuel initial "rom_lit" (Datatypes.S k) (Call outputs "intern_lit" args) s ->
    evalArgs args s = Ok values ->
    invoke P (exec P k) "intern_lit" values s = Ok (replies,t) ->
    Current x (heap s) -> Current x (heap t).

Lemma cut fuel initial k c d s r t :
  site fuel initial "rom_lit" (Datatypes.S k) (Seq c d) s ->
  step P (exec P k) (Seq c d) s = Ok (r,t) ->
  exists flag mid, step P (exec P k) c s = Ok (flag,mid) /\
    match flag with
    | Normal => site fuel initial "rom_lit" (Datatypes.S k) d mid /\
                step P (exec P k) d mid = Ok (r,t)
    | _ => Ok (flag,mid) = Ok (r,t)
    end.
Proof.
  intros Path Run. cbn [step] in Run. destruct (bind_ok Run) as [[flag mid] [A B]].
  exists flag,mid. split; [exact A|]. destruct flag; [|exact B|exact B].
  exact (conj (@Second _ _ _ _ _ _ _ _ _ _ Path A) B).
Qed.

Lemma last_call x fuel initial k outputs args results s r t :
  Continue x fuel initial k ->
  site fuel initial "rom_lit" (Datatypes.S k)
    (Seq (Call outputs "intern_lit" args) (Return results)) s ->
  step P (exec P k) (Seq (Call outputs "intern_lit" args) (Return results)) s = Ok (r,t) ->
  Current x (heap s) -> Current x (heap t).
Proof.
  intros Recur Path Run Good. cbn [step] in Run.
  destruct (bind_ok Run) as [[flag mid] [Enter Exit]].
  destruct (bind_ok Enter) as [vs [Args Rest]].
  destruct (bind_ok Rest) as [[ws after] [Call Done]].
  injection Done as Signal Last. subst flag mid.
  destruct (bind_ok Exit) as [returned [_ Result]].
  injection Result as Flag Final. subst t. rewrite setLocs_heap.
  exact (Recur _ _ _ _ _ _ (@First _ _ _ _ _ _ _ _ _ Path) Args Call Good).
Qed.
Local Opaque AguaCheckerSourceProgram exec invoke run W U add sub mul X64Words.eqb ld64 set64 bound.
Local Ltac reduce_body H :=
  cbn [bind step evalC evalCmp evalE evalArgs evalBin heap locals localsInit nth
       setLocs setLoc setHeap Nat.eqb hd tl negb] in H.

Lemma walk x fuel initial k values s r t :
  Continue x fuel initial k ->
  site fuel initial "rom_lit" (Datatypes.S k) (body AguaCheckerSourceFn1454)
    (State (heap s) (localsInit values)) ->
  step P (exec P k) (body AguaCheckerSourceFn1454) (State (heap s) (localsInit values))
    = Ok (r,t) ->
  Current x (heap s) -> Current x (heap t).
Proof.
  intros Recur Path Body Good.
  cbn [AguaCheckerSourceFn1454 body] in Path,Body.
  destruct (cut _ _ _ _ _ _ _ _ Path Body) as (flag & mid & Head & Tail).
  reduce_body Head. destruct (ld64 (heap s) (tier0 1) (W 0)) as [ptr|err] eqn:Read;
    reduce_body Head; [|discriminate].
  pose proof (front_id_ld64 _ _ _ _ Read) as Val.
  change (poolTop (heap s) = ptr) in Val. subst ptr.
  injection Head as Signal Last. subst flag mid. clear Path Body. destruct Tail as [Path Body].
  destruct (cut _ _ _ _ _ _ _ _ Path Body) as (flag & mid & Head & Tail).
  reduce_body Head. injection Head as Signal Last. subst flag mid.
  clear Path Body. destruct Tail as [Path Body].
  destruct (cut _ _ _ _ _ _ _ _ Path Body) as (flag & mid & Head & Tail).
  reduce_body Head. injection Head as Signal Last. subst flag mid.
  clear Path Body. destruct Tail as [Path Body].

  destruct (cut _ _ _ _ _ _ _ _ Path Body) as (flag & mid & Head & Tail).
  cbn [step] in Head. destruct (bind_ok Head) as [stop [_ BranchStep]]. clear Head.
  destruct stop.
  { destruct (bind_ok BranchStep) as [v [_ Fail]]. discriminate. }
  injection BranchStep as Signal Last. subst flag mid. clear Path Body. destruct Tail as [Path Body].
  destruct (cut _ _ _ _ _ _ _ _ Path Body) as (flag & mid & Head & Tail).
  cbn [step] in Head. destruct (bind_ok Head) as [empty [Test BranchStep]]. clear Head.
  pose proof (@Branch _ _ _ _ _ _ _ _ _ _ _ (@First _ _ _ _ _ _ _ _ _ Path) Test) as Chosen.
  destruct empty.
  - pose proof (last_call _ _ _ _ _ _ _ _ _ _ Recur Chosen BranchStep Good) as Kept.
    destruct flag.
    + cbn [step] in BranchStep. destruct (bind_ok BranchStep) as [[q m] [A B]].
      destruct (bind_ok A) as [vs [_ Next]].
      destruct (bind_ok Next) as [[ws u] [_ Done]].
      injection Done as Signal Last. subst q m.
      destruct (bind_ok B) as [out [_ Returned]]. discriminate.
    + injection Tail as Signal Last. subst t. exact Kept.
    + injection Tail as Signal Last. subst t. exact Kept.
  - injection BranchStep as Signal Last. subst flag mid. clear Path Body.
    destruct Tail as [Path Body].
    destruct (cut _ _ _ _ _ _ _ _ Path Body) as (flag & mid & Head & Tail).
    reduce_body Head.
    match type of Head with
    | context [bound ?index (words ?m ?array)] =>
        destruct (bound index (words m array)) eqn:Room; [|discriminate]
    end.
    injection Head as Signal Last. subst flag mid. clear Path Body. destruct Tail as [Path Body].
    destruct (cut _ _ _ _ _ _ _ _ Path Body) as (flag & mid & Head & Tail).
    reduce_body Head.
    match type of Head with
    | context [bound ?index (words ?m ?array)] =>
        destruct (bound index (words m array)); [|discriminate]
    end.
    injection Head as Signal Last. subst flag mid. clear Path Body. destruct Tail as [Path Body].
    refine (last_call _ _ _ _ _ _ _ _ _ _ Recur Path Body _).
    exact (literal x (heap s) (localsInit values 0%nat) Good Room).
Qed.

End Literal.
Local Transparent exec invoke.

Local Opaque AguaCheckerSourceProgram W U add run.

Definition Leaves x fuel initial :=
  forall owner k outputs f args s tail replies t,
    In f pushes ->
    site fuel initial owner (Datatypes.S k) (Call outputs f args) s ->
    evalArgs args s = Ok (W 0 :: tail) ->
    invoke P (exec P k) f (W 0 :: tail) s = Ok (replies,t) ->
    Current x (heap s) -> Current x (heap t).

Section Prefix.
Variable base : graphs.
Variable fuel : nat.
Variable initial : mem.

Definition Sound n :=
  forall c owner s r t,
    safe c = true ->
    site fuel initial owner n c s ->
    Current base (heap s) ->
    exec P n c s = Ok (r,t) ->
    Current base (heap t).

Lemma descend k owner outputs f args s values replies t :
  Sound k -> ordinary f = true ->
  site fuel initial owner (Datatypes.S k) (Call outputs f args) s ->
  evalArgs args s = Ok values ->
  invoke P (exec P k) f values s = Ok (replies,t) ->
  Current base (heap s) -> Current base (heap t).
Proof.
  intros IH Selected Path Args Call Good.
  unfold invoke in Call. destruct (lookup P f) as [fd|] eqn:Lookup; [|discriminate].
  destruct (bind_ok Call) as [[flag last] [Body Done]].
  injection Done as Replies Final. subst t.
  exact (IH (body fd) f _ _ _ (closed _ checked f fd Selected Lookup)
    (@Descend _ _ _ _ _ _ _ _ _ _ _ _ Path Args Lookup) Good Body).
Qed.

Lemma dispatch k owner outputs f args s values replies t :
  Leaves base fuel initial -> (forall j, (j < Datatypes.S k)%nat -> Sound j) ->
  action f args = true ->
  site fuel initial owner (Datatypes.S k) (Call outputs f args) s ->
  evalArgs args s = Ok values ->
  invoke P (exec P k) f values s = Ok (replies,t) ->
  Current base (heap s) -> Current base (heap t).
Proof.
  intros Support IH Safe Path Args Run Live.
  unfold action in Safe. apply orb_true_iff in Safe as [Push|Others].
  - apply andb_true_iff in Push as [Leaf Zero].
    destruct (first_argument _ _ _ Zero Args) as [tail Equal]. subst values.
    exact (Support owner k outputs f args s tail replies t (AguaLPendingGraphPins.listed _ Leaf) Path Args Run Live).
  - apply orb_true_iff in Others as [Ordinary|Pool].
    + exact (descend _ _ _ _ _ _ _ _ _ (IH k ltac:(lia)) Ordinary Path Args Run Live).
    + apply orb_true_iff in Pool as [Literal|Copy].
      * apply String.eqb_eq in Literal. subst f.
        destruct (@invoke_body _ _ _ _ _ _ _ _ AguaLPendingPinLiteral.lit_code Run)
          as (r & last & Body & _ & Final).
        subst t. destruct k as [|n]; [discriminate Body|].
        rewrite exec_unroll in Body.
        assert (Back : Continue base fuel initial n).
        { intros os es u ws answers after Reached Input Call Good.
          exact (descend n "rom_lit" os "intern_lit" es u ws answers after
            (IH n ltac:(lia)) eq_refl Reached Input Call Good). }
        exact (walk base fuel initial n values s r last Back
          (@Descend _ _ _ _ _ _ _ _ _ _ _ _ Path Args AguaLPendingPinLiteral.lit_code) Body Live).
      * apply andb_true_iff in Copy as [Kind Size].
        rewrite <- (@AguaLInlineBody.eval_args_length args s values Args) in Size.
        destruct values as [|a [|b [|extra rest]]]; try discriminate Size.
        apply orb_true_iff in Kind as [Put|Stack].
        -- apply String.eqb_eq in Put. subst f.
           exact (AguaLPendingPinPool.put _ _ _ _ _ _ _ Live Run).
        -- apply String.eqb_eq in Stack. subst f.
           exact (AguaLPendingPinStack.stack _ _ _ _ _ _ _ Live Run).
Qed.

Lemma next k :
  Leaves base fuel initial ->
  (forall j, (j < Datatypes.S k)%nat -> Sound j) ->
  Sound (Datatypes.S k).
Proof.
  intros Support IH c. induction c as
    [|x e|a j e|a j e|c IHc d IHd|b c IHc d IHd|b c IHc|
     |es|xs f args|e|g e|a tier j e|dest di source si n|dest di source si n|
     x source j e classes|a tier j e];
    intros owner s r t Safe Path Good Run;
    cbn [safe] in Safe;
    try match type of Run with
    | exec _ _ ?code _ = _ => exact (simple base k code s r t Safe Run Good)
    end;
    rewrite exec_unroll in Run.
  - apply andb_true_iff in Safe as [A B]. cbn [step] in Run.
    destruct (bind_ok Run) as [[flag mid] [Prefix Rest]].
    assert (After : Current base (heap mid)).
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
    + apply orb_true_iff in A as [Scratch|Plain].
      * exact (False_rect _ (impossible _ _ _ Good Condition Scratch)).
      * apply (IHc owner s r t Plain Chosen Good). rewrite exec_unroll. exact Result.
    + apply (IHd owner s r t B Chosen Good). rewrite exec_unroll. exact Result.
  - cbn [step] in Run. destruct (bind_ok Run) as [value [Condition Result]].
    destruct value.
    + destruct (bind_ok Result) as [[flag mid] [Body Rest]].
      assert (After : Current base (heap mid)).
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
    exact (dispatch _ _ _ _ _ _ _ _ _ Support IH Safe Path Args Call Good).
Qed.

Lemma sound : Leaves base fuel initial -> forall k, Sound k.
Proof.
  intros Support k. induction k as [k IH] using lt_wf_ind.
  destruct k as [|j].
  - intros c name s r t _ _ _ Run. discriminate.
  - exact (next j Support IH).
Qed.
End Prefix.

Theorem reader x fuel first pv pinned :
  ordinary root = true ->
  Current x (heap first) ->
  Leaves x fuel (heap first) ->
  invoke P (exec P fuel) root actual first = Ok (pv,pinned) ->
  Current x (heap pinned).
Proof.
  intros Active Now Support Run.
  unfold invoke in Run.
  destruct (lookup P root) as [fd|] eqn:Lookup; [|discriminate].
  destruct (bind_ok Run) as [[r last] [Body Done]].
  injection Done as Values Final. subst pinned.
  exact (sound _ _ _ Support fuel (body fd) root _ _ _
    (closed _ checked root fd Active Lookup)
    (@Begin root fuel actual (heap first) fd Lookup) Now Body).
Qed.
End Parser.

End AguaLPendingRomWalk.
Print Assumptions AguaLPendingRomWalk.walk AguaLPendingRomWalk.reader.
