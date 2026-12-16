(** The failed source declaration and the successful physical step
    refer to the same index, with the real guard and dispatcher reads. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat ZArith.ZArith.
From ConLeche Require Import Syntax Frontend X64Words AguaL AguaCheckerSourceProgram
  CachedPending CachedInstallDriver AguaLPreparedSourceRows AguaLInstallationCount
  AguaLInstallRowReads AguaLInstallSourceRows AguaLInstallFoldOrdered AguaLPendingReady AguaLPendingSourceFailure.
Import ListNotations X64Words AguaL CachedInstallDriver AguaLPreparedSourceRows
  AguaLInstallRowReads AguaLInstallSourceRows AguaLPendingSourceFailure.
Open Scope string_scope.
Open Scope nat_scope.
Unset Implicit Arguments.
Module AguaLPendingRowFailure.
Local Opaque AguaCheckerSourceProgram preparedDecls invoke exec install W U.

Definition Reached user levels base i d :=
  exists raw k first last,
    heap first = base /\ SourceRows user levels base raw /\
    Reads k first last user levels raw /\
    Row levels base raw i d /\
    exists pins pinned acc folded,
      invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
        "intern_all_pins" [] first = Ok (pins,pinned) /\
      AguaLInstallFoldOrdered.Ordered AguaCheckerSourceProgram "install_decl_step"
        0 (List.length (preparedDecls user)) (W 0) (heap pinned) acc (heap folded) /\
      AtIndex base i (List.length (preparedDecls user)) acc (heap folded).

Lemma reached input user levels base m count i d :
  AguaLPendingReady.Prepared input user levels base m count ->
  nth_error (preparedDecls user) i = Some d -> Reached user levels base i d.
Proof.
  intros (names & lists & graph & raw & k & signal & first & last &
          _ & _ & _ & _ & Rows & _ & _ & _ & _ & _ & Here & _ & Run) At.
  subst base.
  pose proof (AguaLInstallationCount.traversal k first signal last
    (List.length (preparedDecls user)) (proj1 Rows) Run) as Visits.
  pose proof (source_reads _ _ _ _ _ _ Rows Visits) as All.
  exists raw,k,first,last. split; [reflexivity|]. split; [exact Rows|]. split; [exact All|].
  destruct All as (pv & pinned & acc & folded & packed & compacted &
    Intern & _ & _ & _ & Order & Every & _).
  destruct (proj1 (Every i d) At) as [Physical Called].
  split; [exact Physical|]. exists pv,pinned,acc,folded.
  exact (conj Intern (conj Order Called)).
Qed.

Definition Conflict user levels base imm error :=
  exists i d pre,
    FailureAt imm (preparedDecls user) i d pre error /\ Reached user levels base i d.

Theorem conflict input user levels base m count imm error :
  AguaLPendingReady.Prepared input user levels base m count ->
  (install imm (preparedDecls user) initial = inl error <->
   Conflict user levels base imm error).
Proof.
  intro Ready. rewrite failure. split.
  - intros (i & d & pre & Fail). exists i,d,pre. split; [exact Fail|].
    exact (reached _ _ _ _ _ _ _ _ Ready (proj1 Fail)).
  - intros (i & d & pre & Fail & _). exists i,d,pre. exact Fail.
Qed.

Theorem installed input user levels base m count imm :
  AguaLPendingReady.Prepared input user levels base m count ->
  ((forall error, ~ Conflict user levels base imm error) <->
    exists p, install imm (preparedDecls user) initial = inr p).
Proof.
  intro Ready. split.
  - intro No. destruct (install imm (preparedDecls user) initial) as [error|p] eqn:Result.
    + exfalso. apply (No error). exact (proj1 (conflict _ _ _ _ _ _ _ error Ready) Result).
    + exists p. reflexivity.
  - intros (p & Success) error Fail.
    pose proof (proj2 (conflict _ _ _ _ _ _ _ error Ready) Fail) as Result.
    rewrite Success in Result. discriminate.
Qed.
End AguaLPendingRowFailure.
Print Assumptions AguaLPendingRowFailure.reached AguaLPendingRowFailure.conflict
  AguaLPendingRowFailure.installed.
