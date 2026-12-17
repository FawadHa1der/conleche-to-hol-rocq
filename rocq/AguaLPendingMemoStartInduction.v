(** Run the same source induction for two different stamp
    predicates on array 53. The exceptional calls of the weaker
    induction are the putter and clearer. The stronger induction
    instead stops at the enclosing inst_lp_core boundary.
    The proof follows AguaLPendingStampCalls for array 105. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaMemoLayout AguaLProtectedArray AguaLProtectedControlCell
  AguaLPendingMemoSortFrame
  AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaMemoLayout AguaLProtectedArray AguaLProtectedControlCell.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingMemoStartInduction.
Local Notation P := AguaCheckerSourceProgram.
Definition footprint allowed c :=
  arraySafeb 53 allowed c && controlSafeb (W 56) allowed c.
Definition check (allowed special : string -> bool) (p : program) := forallb (fun e =>
  (negb (allowed (fst e)) || special (fst e)) || footprint allowed (body (snd e))) p.

Section Rules.
Variables allowed special : string -> bool.
Variable Mark : mem -> Prop.
Definition Static := check allowed special P = true.
Definition Frame := forall m t, AguaLPendingMemoSortFrame.Fixed m t -> Mark m -> Mark t.
Definition Exceptional := forall name k args s vs t, special name = true ->
    invoke P (exec P k) name args s = Ok (vs,t) -> Mark (heap s) -> Mark (heap t).
Lemma closed p :
  check allowed special p = true -> forall name fd,
  allowed name = true -> special name = false -> lookup p name = Some fd ->
  footprint allowed (body fd) = true.
Proof.
  induction p as [|[key decl] rest IH]; intros Program name fd Yes Plain Find; [discriminate|].
  cbn [check forallb fst snd] in Program. apply andb_true_iff in Program as [Head Tail].
  cbn [lookup] in Find. destruct (String.eqb name key) eqn:Same.
  - apply String.eqb_eq in Same. subst name. injection Find as Eq. subst fd.
    rewrite Yes,Plain in Head. exact Head.
  - exact (IH Tail name fd Yes Plain Find).
Qed.

Local Opaque AguaCheckerSourceProgram U W add mul.

Definition blocked (_ : string) := false.
Lemma atomic fuel c s r t :
  Frame -> arraySafeb 53 blocked c = true -> controlSafeb (W 56) blocked c = true ->
  step AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel) c s = Ok (r,t) ->
  Mark (heap s) -> Mark (heap t).
Proof.
  intros FrameOK A C Run.
  assert (Arr : ArrayClosed 53 blocked AguaCheckerSourceProgram).
  { intros name fd F. discriminate F. }
  assert (Ctl : ControlClosed (W 56) blocked AguaCheckerSourceProgram).
  { intros name fd F. discriminate F. }
  refine (FrameOK (heap s) (heap t) _). split.
  - exact (exec_array_preserved 53 blocked AguaCheckerSourceProgram (Datatypes.S fuel)
      Arr c s r t A Run (tier0 53) eq_refl).
  - exact (exec_control_preserved (W 56) blocked AguaCheckerSourceProgram (Datatypes.S fuel)
      Ctl c s r t C Run).
Qed.

Definition Sound k := forall c s r t,
  footprint allowed c = true ->
  exec AguaCheckerSourceProgram k c s = Ok (r,t) ->
  Mark (heap s) -> Mark (heap t).

Lemma call k : Static -> Exceptional -> Sound k -> forall name args s ws t, allowed name = true ->
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
    name args s = Ok (ws,t) ->
  Mark (heap s) -> Mark (heap t).
Proof.
  intros StaticOK Modify IH name args s ws t Yes Run Good. destruct (special name) eqn:Writer.
  - exact (Modify name k args s ws t Writer Run Good).
  - destruct (lookup AguaCheckerSourceProgram name) as [fd|] eqn:Find.
    + destruct (@invoke_body _ _ _ _ _ _ _ _ Find Run) as (sig & last & Body & _ & Final).
      subst t. exact (IH (body fd) (State (heap s) (localsInit args)) sig last
        (closed _ StaticOK _ _ Yes Writer Find) Body Good).
    + unfold invoke in Run. rewrite Find in Run. discriminate.
Qed.

Local Ltac straight fuel A C Run Before FrameOK :=
  match type of Run with
  | step _ _ ?cmd ?start = Ok (?flag,?last) =>
      exact (atomic fuel cmd start flag last FrameOK A C Run Before)
  end.

Lemma next fuel : Static -> Frame -> Exceptional -> Sound fuel -> Sound (Datatypes.S fuel).
Proof.
  intros StaticOK FrameOK Modify IH c. induction c as
    [|x e|a j e|a j e|c IHc d IHd|b c IHc d IHd|b c IHc|
     |es|xs f args|e|g e|a tier j e|dest di source si n|dest di source si n|
     x source j e classes|a tier j e];
    intros s sig t Good Run Before; unfold footprint in Good;
    apply andb_true_iff in Good as [A C]; rewrite exec_unroll in Run.
  - straight fuel A C Run Before FrameOK.
  - straight fuel A C Run Before FrameOK.
  - straight fuel A C Run Before FrameOK.
  - straight fuel A C Run Before FrameOK.
  - cbn [arraySafeb] in A. cbn [controlSafeb] in C.
    apply andb_true_iff in A as [A1 A2]. apply andb_true_iff in C as [C1 C2].
    cbn [step] in Run.
    destruct (bind_ok Run) as [[flag mid] [First Rest]].
    assert (Kept : Mark (heap mid)).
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
    assert (Safe : footprint allowed c = true) by (unfold footprint; rewrite A,C; reflexivity).
    cbn [step] in Run. destruct (bind_ok Run) as [test [_ Branch]]. destruct test.
    + destruct (bind_ok Branch) as [[flag mid] [Body Rest]].
      pose proof (IHc s flag mid Safe Body Before) as Kept. destruct flag.
      * exact (IH (While b c) mid sig t Safe Rest Kept).
      * injection Rest as Signal Last. subst t. exact Kept.
      * injection Rest as Signal Last. subst t. exact Kept.
    + injection Branch as Signal Last. subst t. exact Before.
  - straight fuel A C Run Before FrameOK.
  - straight fuel A C Run Before FrameOK.
  - cbn [step] in Run. destruct (bind_ok Run) as [vs [_ Rest]].
    destruct (bind_ok Rest) as [[ws mid] [Call Result]].
    injection Result as Signal Last. subst t. rewrite setLocs_heap.
    exact (call fuel StaticOK Modify IH f vs s ws mid A Call Before).
  - straight fuel A C Run Before FrameOK.
  - straight fuel A C Run Before FrameOK.
  - straight fuel A C Run Before FrameOK.
  - straight fuel A C Run Before FrameOK.
  - straight fuel A C Run Before FrameOK.
  - straight fuel A C Run Before FrameOK.
  - straight fuel A C Run Before FrameOK.
Qed.

Theorem sound fuel : Static -> Frame -> Exceptional -> Sound fuel.
Proof.
  intros StaticOK FrameOK Modify. induction fuel as [|fuel IH].
  - intros c s r t Safe Run. discriminate.
  - exact (next fuel StaticOK FrameOK Modify IH).
Qed.

Theorem invoke_safe name k args s ws t :
  Static -> Frame -> Exceptional -> allowed name = true ->
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
    name args s = Ok (ws,t) ->
  Mark (heap s) -> Mark (heap t).
Proof.
  intros StaticOK FrameOK Modify.
  exact (call k StaticOK Modify (sound k StaticOK FrameOK Modify) name args s ws t).
Qed.
End Rules.
End AguaLPendingMemoStartInduction.
