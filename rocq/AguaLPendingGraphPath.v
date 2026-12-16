(** Follow successful prefixes of an installation subcall.  All writes
    allowed here preserve the physical observations.  In particular the
    tiered table writes in tbl_row_set lie above the arena arrays. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaWriteRecord AguaLHoistFrame AguaLHoistEffects
  AguaLPendingGraphState AguaLPendingLqPath AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaWriteRecord AguaLHoistFrame AguaLHoistEffects
  AguaLPendingGraphState AguaLPendingLqPath.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingGraphPath.
Local Notation P := AguaCheckerSourceProgram.

Record domain := Domain {
  ordinary : string -> bool;
  leaf : string -> list expr -> bool;
  skipThen : cond -> bool
}.

Definition primitive c := hoistSafeb (fun _ => false) c ||
  match c with St64T a _ _ _ => (75 <=? a)%nat | _ => false end.
Fixpoint safe spec c :=
  match c with
  | Seq a b => safe spec a && safe spec b
  | Ite test a b => (skipThen spec test || safe spec a) && safe spec b
  | While _ a => safe spec a
  | Call _ f args => ordinary spec f || leaf spec f args
  | _ => primitive c
  end.
Definition check spec (p:program) :=
  forallb (fun e => negb (ordinary spec (fst e)) || safe spec (body (snd e))) p.
Lemma closed spec p :
  check spec p = true -> forall name fd,
  ordinary spec name = true -> lookup p name = Some fd -> safe spec (body fd) = true.
Proof.
  induction p as [|[key decl] rest IH]; intros Program name fd Yes Find; [discriminate|].
  cbn [check forallb fst snd] in Program. apply andb_true_iff in Program as [Head Tail].
  cbn [lookup] in Find. destruct (String.eqb name key) eqn:Same.
  - apply String.eqb_eq in Same. subst name. injection Find as Eq. subst fd.
    rewrite Yes in Head. exact Head.
  - exact (IH Tail name fd Yes Find).
Qed.

Local Opaque AguaCheckerSourceProgram W U.
Lemma high m a u i v : (75 <= a)%nat -> HoistFrame m (set64 m (tierA a u) i v).
Proof.
  intro H. constructor.
  - intros b Low Other. apply words_set64_other. intro E. subst b. cbn [arr tierA] in Low. lia.
  - intro b. apply size_set64.
  - intros j Low. unfold readWord. rewrite words_set64_other; [reflexivity|].
    intro E. apply (f_equal arr) in E. cbn [arr tier0 tierA] in E. lia.
  - intro b. reflexivity.
Qed.

Lemma simple k c s r t :
  primitive c = true -> exec P (Datatypes.S k) c s = Ok (r,t) ->
  HoistFrame (heap s) (heap t).
Proof.
  intros Safe Run. apply orb_true_iff in Safe as [Usual|Tiered].
  - assert (NoCalls : HoistClosed (fun _ => false) P).
    { intros f fd Bad. discriminate. }
    exact (hoist_exec_frame _ _ NoCalls _ _ _ _ _ Usual Run).
  - destruct c as [|x e|a j e|a j e|c d|b c d|b c|
      |es|xs f args|e|g e|a tier index value|dest di source si n|dest di source si n|
      x source j e classes|a tier index value]; try discriminate Tiered.
    apply Nat.leb_le in Tiered.
    rewrite exec_unroll in Run. cbn [step] in Run.
    destruct (bind_ok Run) as [u [_ Rest]].
    destruct (bind_ok Rest) as [j [_ Last]].
    destruct (bind_ok Last) as [v [_ Write]].
    destruct (bound j (words (heap s) (tierA a u))); [|discriminate].
    injection Write as Signal Done. subst t. exact (high _ _ _ _ _ Tiered).
Qed.

Lemma preserve x m t : HoistFrame m t -> Observed x m -> Observed x t.
Proof.
  intro Frame. refine (AguaLPendingGraphState.read x m t _).
  split; [intro c; exact (AguaLHoistFrame.store c _ _ Frame)|].
  split; [|split; [|split]].
  all: intro u; apply (hoist_frame_arrays _ _ Frame);
    [cbn [arr tierA]; lia|intro Same; apply (f_equal arr) in Same; discriminate].
Qed.

Section Path.
Variable spec : domain.
Variable Inv : mem -> Prop.
Variable root : string.
Variable fuel : nat.
Variable actual : list word.
Variable initial : mem.
Local Notation site := (Reach root fuel actual initial).

Definition Leaves :=
  forall owner k outputs f args s values replies t,
    leaf spec f args = true ->
    site owner (Datatypes.S k) (Call outputs f args) s ->
    evalArgs args s = Ok values ->
    invoke P (exec P k) f values s = Ok (replies,t) ->
    Inv (heap s) -> Inv (heap t).

Hypothesis Program : check spec P = true.
Hypothesis Stable : forall m t, HoistFrame m t -> Inv m -> Inv t.
Hypothesis Impossible : forall s test,
  Inv (heap s) -> evalC test s = Ok true -> skipThen spec test = true -> False.
Hypothesis Support : Leaves.

Definition Sound n :=
  forall c owner s r t,
    safe spec c = true -> site owner n c s -> Inv (heap s) ->
    exec P n c s = Ok (r,t) -> Inv (heap t).

Lemma descend k owner outputs f args s values replies t :
  Sound k -> ordinary spec f = true ->
  site owner (Datatypes.S k) (Call outputs f args) s ->
  evalArgs args s = Ok values ->
  invoke P (exec P k) f values s = Ok (replies,t) ->
  Inv (heap s) -> Inv (heap t).
Proof.
  intros IH Selected Path Args Call Good.
  unfold invoke in Call. destruct (lookup P f) as [fd|] eqn:Lookup; [|discriminate].
  destruct (bind_ok Call) as [[flag last] [Body Done]].
  injection Done as Replies Final. subst t.
  exact (IH (body fd) f _ _ _ (closed _ _ Program f fd Selected Lookup)
    (@Descend _ _ _ _ _ _ _ _ _ _ _ _ Path Args Lookup) Good Body).
Qed.

Lemma next k : Sound k -> Sound (Datatypes.S k).
Proof.
  intros IH c. induction c as
    [|x e|a j e|a j e|c IHc d IHd|b c IHc d IHd|b c IHc|
     |es|xs f args|e|g e|a tier j e|dest di source si n|dest di source si n|
     x source j e classes|a tier j e];
    intros owner s r t Safe Path Good Run;
    cbn [safe] in Safe;
    try match type of Run with
    | exec _ _ ?code _ = _ => exact (Stable _ _ (simple k code s r t Safe Run) Good)
    end;
    rewrite exec_unroll in Run.
  - apply andb_true_iff in Safe as [A B]. cbn [step] in Run.
    destruct (bind_ok Run) as [[flag mid] [Prefix Rest]].
    assert (After : Inv (heap mid)).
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
      * exact (False_rect _ (Impossible _ _ Good Condition Scratch)).
      * apply (IHc owner s r t Plain Chosen Good). rewrite exec_unroll. exact Result.
    + apply (IHd owner s r t B Chosen Good). rewrite exec_unroll. exact Result.
  - cbn [step] in Run. destruct (bind_ok Run) as [value [Condition Result]].
    destruct value.
    + destruct (bind_ok Result) as [[flag mid] [Body Rest]].
      assert (After : Inv (heap mid)).
      { apply (IHc owner s flag mid Safe (@LoopBody _ _ _ _ _ _ _ _ _ Path Condition) Good).
        rewrite exec_unroll. exact Body. }
      destruct flag.
      * exact (IH (While b c) owner mid r t Safe
          (@Iterate _ _ _ _ _ _ _ _ _ _ Path Condition Body) After Rest).
      * injection Rest as Signal Last. subst t. exact After.
      * injection Rest as Signal Last. subst t. exact After.
    + injection Result as Signal Last. subst t. exact Good.
  - cbn [step] in Run.
    destruct (bind_ok Run) as [values [Args Rest]].
    destruct (bind_ok Rest) as [[replies mid] [Call Result]].
    injection Result as Signal Last. subst t. rewrite setLocs_heap.
    apply orb_true_iff in Safe as [Go|Stop].
    + exact (descend _ _ _ _ _ _ _ _ _ IH Go Path Args Call Good).
    + exact (Support _ _ _ _ _ _ _ _ _ Stop Path Args Call Good).
Qed.

Lemma sound k : Sound k.
Proof.
  induction k as [|j IH].
  - intros c name s r t _ _ _ Run. discriminate.
  - exact (next j IH).
Qed.

Theorem call s values t :
  ordinary spec root = true -> heap s = initial -> Inv initial ->
  invoke P (exec P fuel) root actual s = Ok (values,t) ->
  Inv (heap t).
Proof.
  intros Allowed First Good Run.
  unfold invoke in Run. destruct (lookup P root) as [fd|] eqn:Lookup; [|discriminate].
  destruct (bind_ok Run) as [[r last] [Body Done]].
  injection Done as Values Final. subst t. rewrite First in Body.
  exact (sound fuel (body fd) root _ _ _
    (closed _ _ Program root fd Allowed Lookup)
    (@Begin root fuel actual initial fd Lookup) Good Body).
Qed.
End Path.
End AguaLPendingGraphPath.
Print Assumptions AguaLPendingGraphPath.preserve AguaLPendingGraphPath.call.
