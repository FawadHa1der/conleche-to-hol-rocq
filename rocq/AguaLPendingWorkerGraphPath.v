(** Reach records prefixes, with no success requirement on a suffix.
    At a successful root the selected suffix is forced. Follow exactly
    the selected branch and the remaining loop iterations to transport
    a graph observation from a comparison site to the common final heap. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLPendingGraphState AguaLPendingLqPath
  AguaLPendingWorkerGraphCode AguaLPendingWorkerGraphFlow
  AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLPendingGraphState AguaLPendingLqPath
  AguaLPendingWorkerGraphCode AguaLPendingWorkerGraphFlow.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingWorkerGraphPath.
Local Notation P := AguaCheckerSourceProgram.

Local Opaque AguaCheckerSourceProgram W U.
Section Route.
Variable root : string.
Variable fuel : nat.
Variable actual : list word.
Variable initial : mem.
Local Notation site := (Reach root fuel actual initial).
Variable x : graphs.
Variable final : mem.
Hypothesis Support : Leaves root fuel actual initial.

Definition Below m := forall y, Observed y m -> Advance y final.
Definition Split n c s := silent c = true \/
  (safe c = true /\ Advance x (heap s) /\
    exists flag last, exec P n c s = Ok (flag,last) /\ Below (heap last)).

Lemma frame_before n c owner s r t :
  safe c = true -> site owner n c s -> exec P n c s = Ok (r,t) ->
  Below (heap t) -> Below (heap s).
Proof.
  intros Safe Path Run End y Before.
  destruct (sound _ _ _ _ Support n c owner s r t Safe Path Run y Before)
    as (z & Seen & Grow).
  exact (prior _ _ _ Grow (End z Seen)).
Qed.

Lemma forward k c owner s r t :
  safe c = true -> site owner (Datatypes.S k) c s ->
  step P (exec P k) c s = Ok (r,t) ->
  Advance x (heap s) -> Advance x (heap t).
Proof.
  intros Safe Path Run (y & Seen & Grow).
  refine (prior _ _ _ Grow (sound _ _ _ _ Support _ _ _ _ r t Safe Path _ y Seen)).
  rewrite exec_unroll. exact Run.
Qed.

Lemma left_side owner k a b s :
  site owner (Datatypes.S k) (Seq a b) s ->
  Split (Datatypes.S k) (Seq a b) s -> Split (Datatypes.S k) a s.
Proof.
  intros Path [Quiet|(Safe & Start & r & t & Run & End)].
  - left. exact (proj1 (proj1 (andb_true_iff _ _) Quiet)).
  - apply andb_true_iff in Safe as [A B].
    rewrite exec_unroll in Run. cbn [step] in Run.
    destruct (bind_ok Run) as [[flag mid] [First Rest]].
    right. split; [exact A|]. split; [exact Start|].
    exists flag,mid. split; [rewrite exec_unroll;exact First|]. destruct flag.
    + refine (frame_before _ b owner mid r t B (@Second _ _ _ _ _ _ _ _ _ _ Path First) _ End).
      rewrite exec_unroll. exact Rest.
    + injection Rest as Signal Last. subst t. exact End.
    + injection Rest as Signal Last. subst t. exact End.
Qed.

Lemma right_side owner k a b s mid :
  site owner (Datatypes.S k) (Seq a b) s ->
  Split (Datatypes.S k) (Seq a b) s ->
  step P (exec P k) a s = Ok (Normal,mid) -> Split (Datatypes.S k) b mid.
Proof.
  intros Path [Quiet|(Safe & Start & r & t & Run & End)] Prefix.
  - left. exact (proj2 (proj1 (andb_true_iff _ _) Quiet)).
  - apply andb_true_iff in Safe as [A B].
    rewrite exec_unroll in Run. cbn [step] in Run. rewrite Prefix in Run.
    right. split; [exact B|]. split.
    + exact (forward _ _ _ _ _ _ A (@First _ _ _ _ _ _ _ _ _ Path) Prefix Start).
    + exists r,t. split; [rewrite exec_unroll;exact Run|exact End].
Qed.

Lemma conditional k test a b s value :
  Split (Datatypes.S k) (Ite test a b) s ->
  evalC test s = Ok value ->
  Split (Datatypes.S k) (if value then a else b) s.
Proof.
  intros [Quiet|(Safe & Start & r & t & Run & End)] Test.
  - left. apply andb_true_iff in Quiet as [A B]. destruct value;assumption.
  - right. apply andb_true_iff in Safe as [A B]. split; [destruct value;assumption|].
    split; [exact Start|]. exists r,t. split; [|exact End].
    rewrite exec_unroll in Run |- *. cbn [step] in Run. rewrite Test in Run.
    destruct value;exact Run.
Qed.

Lemma loop owner k test a s :
  site owner (Datatypes.S k) (While test a) s ->
  Split (Datatypes.S k) (While test a) s ->
  evalC test s = Ok true -> Split (Datatypes.S k) a s.
Proof.
  intros Path [Quiet|(Safe & Start & r & t & Run & End)] Test.
  - left. exact Quiet.
  - rewrite exec_unroll in Run. cbn [step] in Run. rewrite Test in Run. cbn [bind] in Run.
    destruct (bind_ok Run) as [[flag mid] [Body Rest]].
    right. split; [exact Safe|]. split; [exact Start|].
    exists flag,mid. split; [rewrite exec_unroll;exact Body|]. destruct flag.
    + exact (frame_before _ _ _ _ _ _ Safe
        (@Iterate _ _ _ _ _ _ _ _ _ _ Path Test Body) Rest End).
    + injection Rest as Signal Last. subst t. exact End.
    + injection Rest as Signal Last. subst t. exact End.
Qed.

Lemma reenter owner k test a s mid :
  site owner (Datatypes.S k) (While test a) s ->
  Split (Datatypes.S k) (While test a) s ->
  evalC test s = Ok true ->
  step P (exec P k) a s = Ok (Normal,mid) -> Split k (While test a) mid.
Proof.
  intros Path [Quiet|(Safe & Start & r & t & Run & End)] Test Body.
  - left. exact Quiet.
  - rewrite exec_unroll in Run. cbn [step] in Run. rewrite Test in Run. cbn [bind] in Run.
    rewrite Body in Run. right. split; [exact Safe|]. split.
    + exact (forward _ _ _ _ _ _ Safe (@LoopBody _ _ _ _ _ _ _ _ _ Path Test) Body Start).
    + exists r,t. exact (conj Run End).
Qed.

Lemma descend k outputs f args s values fd :
  Split (Datatypes.S k) (Call outputs f args) s ->
  evalArgs args s = Ok values -> lookup P f = Some fd ->
  Split k (body fd) (State (heap s) (localsInit values)).
Proof.
  intros [Quiet|(Safe & Start & r & t & Run & End)] Args Lookup.
  - left. exact (proj2 (closed _ checked _ _ Lookup) Quiet).
  - apply orb_true_iff in Safe as [Allowed|Stop].
    + rewrite exec_unroll in Run. cbn [step] in Run. rewrite Args in Run. cbn [bind] in Run.
      destruct (bind_ok Run) as [[vs u] [Call Result]].
      injection Result as Signal Last. subst t. rewrite setLocs_heap in End.
      destruct (@invoke_body _ _ _ _ _ _ _ _ Lookup Call)
        as (flag & mid & Body & _ & Final). subst u.
      right. split; [exact (proj1 (closed _ checked _ _ Lookup) Allowed)|].
      split; [exact Start|]. exists flag,mid. exact (conj Body End).
    + left. exact (proj2 (closed _ checked _ _ Lookup) (leaf_hidden f Stop)).
Qed.

Theorem split_path replies owner n c s :
  ordinary root = true -> run P fuel root actual initial = Ok (replies,final) ->
  Observed x initial -> site owner n c s -> Split n c s.
Proof.
  intros Allowed Run Seen Path. induction Path as
    [fd Lookup|owner k a b s Path IH|owner k a b s mid Path IH Prefix
    |owner k test a b s value Path IH Guard|owner k test a s Path IH Guard
    |owner k test a s mid Path IH Guard Body
    |owner k outputs f args s values fd Path IH Args Lookup].
  - destruct (start root fuel actual initial replies final Allowed Run)
      as (decl & flag & last & Found & Safe & Body & Last).
    rewrite Lookup in Found. injection Found as Same. subst decl.
    right. split; [exact Safe|]. split; [exact (stay _ _ Seen)|].
    exists flag,last. split; [exact Body|]. rewrite Last.
    intros y Good. exact (stay _ _ Good).
  - exact (left_side _ _ _ _ _ Path IH).
  - exact (right_side _ _ _ _ _ _ Path IH Prefix).
  - exact (conditional _ _ _ _ _ _ IH Guard).
  - exact (loop _ _ _ _ _ Path IH Guard).
  - exact (reenter _ _ _ _ _ _ Path IH Guard Body).
  - exact (descend _ _ _ _ _ _ _ IH Args Lookup).
Qed.

Theorem location replies owner k outputs a b s :
  ordinary root = true -> run P fuel root actual initial = Ok (replies,final) ->
  Observed x initial ->
  site owner (Datatypes.S k) (Call outputs "lvl_eq_c" [a;b]) s ->
  exists y, Observed y (heap s) /\ Grows x y /\ Advance y final.
Proof.
  intros Allowed Run Seen Path.
  destruct (split_path _ _ _ _ _ Allowed Run Seen Path)
    as [Quiet|(Safe & (y & SeenAt & Grow) & r & u & Body & End)].
  - change (hidden "lvl_eq_c" = true) in Quiet. rewrite compare_visible in Quiet. discriminate Quiet.
  - exists y. split; [exact SeenAt|]. split; [exact Grow|].
    exact (frame_before _ _ _ _ _ _ Safe Path Body End y SeenAt).
Qed.
End Route.
End AguaLPendingWorkerGraphPath.
Print Assumptions AguaLPendingWorkerGraphPath.split_path AguaLPendingWorkerGraphPath.location.
