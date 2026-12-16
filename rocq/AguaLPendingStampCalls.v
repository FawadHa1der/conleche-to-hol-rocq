(** The phase-B dispatcher may restore CTL from another table. All
    statements outside this dispatcher and its caller are checked here.
    The two LQ writers use their exact successful-execution theorems.
    Neither the recursive checker nor its loop bodies need a call-depth
    bound beyond the explicit interpreter fuel. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaMemoLayout AguaLProtectedArray AguaLProtectedControlCell
  AguaLPendingLevelMemo AguaLPendingLqReset AguaLPendingStampPut AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaMemoLayout AguaLProtectedArray AguaLProtectedControlCell
  AguaLPendingLevelMemo AguaLPendingLqReset.
Open Scope string_scope.
Open Scope nat_scope.
Unset Implicit Arguments.
Module AguaLPendingStampCalls.

Definition allowed name := negb (String.eqb name "check" || String.eqb name "check_b").
Definition special name := String.eqb name "lq_put" || String.eqb name "lq_clear".
Definition footprint c :=
  arraySafeb 105 allowed c && controlSafeb (W 116) allowed c.
Definition check (p : program) := forallb (fun e =>
  (negb (allowed (fst e)) || special (fst e)) || footprint (body (snd e))) p.
Lemma checked : check AguaCheckerSourceProgram = true.
Proof. vm_compute. reflexivity. Qed.

Lemma closed p :
  check p = true -> forall name fd,
  allowed name = true -> special name = false -> lookup p name = Some fd ->
  footprint (body fd) = true.
Proof.
  induction p as [|[key decl] rest IH]; intros Program name fd Yes Plain Find; [discriminate|].
  cbn [check forallb fst snd] in Program. apply andb_true_iff in Program as [Head Tail].
  cbn [lookup] in Find. destruct (String.eqb name key) eqn:Same.
  - apply String.eqb_eq in Same. subst name. injection Find as Eq. subst fd.
    rewrite Yes,Plain in Head. exact Head.
  - exact (IH Tail name fd Yes Plain Find).
Qed.

Local Opaque AguaCheckerSourceProgram U W add mul.

Lemma frame m t :
  words t (tier0 105) = words m (tier0 105) ->
  readWord t (tier0 1) (W 116) = readWord m (tier0 1) (W 116) ->
  Bounded m -> Bounded t.
Proof.
  intros Array Ctl Before.
  assert (Same : memoStamp schema t = memoStamp schema m).
  { unfold memoStamp. cbn [schema memoControl]. rewrite Ctl. reflexivity. }
  unfold Bounded. rewrite Same. unfold memoSlotStamp, memoSlots, len64, readWord.
  cbn [schema memoArray]. rewrite Array. exact Before.
Qed.

Definition blocked (_ : string) := false.
Lemma atomic fuel c s r t :
  arraySafeb 105 blocked c = true -> controlSafeb (W 116) blocked c = true ->
  step AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel) c s = Ok (r,t) ->
  Bounded (heap s) -> Bounded (heap t).
Proof.
  intros A C Run.
  assert (Arr : ArrayClosed 105 blocked AguaCheckerSourceProgram).
  { intros name fd F. discriminate F. }
  assert (Ctl : ControlClosed (W 116) blocked AguaCheckerSourceProgram).
  { intros name fd F. discriminate F. }
  apply frame.
  - exact (exec_array_preserved 105 blocked AguaCheckerSourceProgram (Datatypes.S fuel)
      Arr c s r t A Run (tier0 105) eq_refl).
  - exact (exec_control_preserved (W 116) blocked AguaCheckerSourceProgram (Datatypes.S fuel)
      Ctl c s r t C Run).
Qed.

Definition Sound k := forall c s r t,
  footprint c = true ->
  exec AguaCheckerSourceProgram k c s = Ok (r,t) ->
  Bounded (heap s) -> Bounded (heap t).

Lemma call k : Sound k -> forall name args s ws t, allowed name = true ->
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
    name args s = Ok (ws,t) ->
  Bounded (heap s) -> Bounded (heap t).
Proof.
  intros IH name args s ws t Yes Run Good. destruct (special name) eqn:Writer.
  - unfold special in Writer. apply orb_true_iff in Writer as [Put|Clear].
    + apply String.eqb_eq in Put. subst name. exact (AguaLPendingStampPut.put _ _ _ _ _ Run Good).
    + apply String.eqb_eq in Clear. subst name. exact (AguaLPendingStampPut.clear _ _ _ _ _ Run Good).
  - destruct (lookup AguaCheckerSourceProgram name) as [fd|] eqn:Find.
    + destruct (@invoke_body _ _ _ _ _ _ _ _ Find Run) as (sig & last & Body & _ & Final).
      subst t. exact (IH (body fd) (State (heap s) (localsInit args)) sig last
        (closed _ checked _ _ Yes Writer Find) Body Good).
    + unfold invoke in Run. rewrite Find in Run. discriminate.
Qed.

Local Ltac straight fuel A C Run Before :=
  match type of Run with
  | step _ _ ?cmd ?start = Ok (?flag,?last) =>
      exact (atomic fuel cmd start flag last A C Run Before)
  end.

Lemma next fuel : Sound fuel -> Sound (Datatypes.S fuel).
Proof.
  intros IH c. induction c as
    [|x e|a j e|a j e|c IHc d IHd|b c IHc d IHd|b c IHc|
     |es|xs f args|e|g e|a tier j e|dest di source si n|dest di source si n|
     x source j e classes|a tier j e];
    intros s sig t Good Run Before; unfold footprint in Good;
    apply andb_true_iff in Good as [A C]; rewrite exec_unroll in Run.
  - straight fuel A C Run Before.
  - straight fuel A C Run Before.
  - straight fuel A C Run Before.
  - straight fuel A C Run Before.
  - cbn [arraySafeb] in A. cbn [controlSafeb] in C.
    apply andb_true_iff in A as [A1 A2]. apply andb_true_iff in C as [C1 C2].
    cbn [step] in Run.
    destruct (bind_ok Run) as [[flag mid] [First Rest]].
    assert (Kept : Bounded (heap mid)).
    { apply (IHc s flag mid); [unfold footprint; rewrite A1,C1; reflexivity|exact First|exact Before]. }
    destruct flag.
    + apply (IHd mid sig t); [unfold footprint; rewrite A2,C2; reflexivity|exact Rest|exact Kept].
    + injection Rest as Signal Last. subst t. exact Kept.
    + injection Rest as Signal Last. subst t. exact Kept.
  - cbn [arraySafeb] in A. cbn [controlSafeb] in C.
    apply andb_true_iff in A as [A1 A2]. apply andb_true_iff in C as [C1 C2].
    cbn [step] in Run. destruct (bind_ok Run) as [test [_ Branch]]. destruct test.
    + apply (IHc s sig t); [unfold footprint; rewrite A1,C1; reflexivity|exact Branch|exact Before].
    + apply (IHd s sig t); [unfold footprint; rewrite A2,C2; reflexivity|exact Branch|exact Before].
  - cbn [arraySafeb] in A. cbn [controlSafeb] in C.
    assert (Safe : footprint c = true) by (unfold footprint; rewrite A,C; reflexivity).
    cbn [step] in Run. destruct (bind_ok Run) as [test [_ Branch]]. destruct test.
    + destruct (bind_ok Branch) as [[flag mid] [Body Rest]].
      pose proof (IHc s flag mid Safe Body Before) as Kept. destruct flag.
      * exact (IH (While b c) mid sig t Safe Rest Kept).
      * injection Rest as Signal Last. subst t. exact Kept.
      * injection Rest as Signal Last. subst t. exact Kept.
    + injection Branch as Signal Last. subst t. exact Before.
  - straight fuel A C Run Before.
  - straight fuel A C Run Before.
  - cbn [step] in Run. destruct (bind_ok Run) as [vs [_ Rest]].
    destruct (bind_ok Rest) as [[ws mid] [Call Result]].
    injection Result as Signal Last. subst t. rewrite setLocs_heap.
    exact (call fuel IH f vs s ws mid A Call Before).
  - straight fuel A C Run Before.
  - straight fuel A C Run Before.
  - straight fuel A C Run Before.
  - straight fuel A C Run Before.
  - straight fuel A C Run Before.
  - straight fuel A C Run Before.
  - straight fuel A C Run Before.
Qed.

Theorem sound fuel : Sound fuel.
Proof.
  induction fuel as [|fuel IH].
  - intros c s r t Safe Run. discriminate.
  - exact (next fuel IH).
Qed.

Theorem invoke_safe name k args s ws t :
  allowed name = true ->
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
    name args s = Ok (ws,t) ->
  Bounded (heap s) -> Bounded (heap t).
Proof. exact (call k (sound k) name args s ws t). Qed.
End AguaLPendingStampCalls.
Print Assumptions AguaLPendingStampCalls.checked AguaLPendingStampCalls.sound
  AguaLPendingStampCalls.invoke_safe.
