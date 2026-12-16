(** Check the actual intern bodies. Inside each body the only permitted
    effect is a push to its own table at a literal tier. All find,
    hash and component comparisons run in a heap-preserving fragment. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLReadOnlyCalls AguaLArenaHandle AguaLArenaSchemas
  AguaLPendingPinPushes AguaLPendingPinWrites
  AguaLPendingWorkerInternerFrame AguaLPendingWorkerPushViews
  AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLReadOnlyCalls AguaLArenaHandle AguaLArenaSchemas
  AguaLPendingPinPushes AguaLPendingPinWrites
  AguaLPendingWorkerInternerFrame AguaLPendingWorkerPushViews.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingWorkerInternerViews.
Local Notation P := AguaCheckerSourceProgram.

Definition reader f := existsb (String.eqb f)
  ["app_find";"bvar_find";"const_find";"forall_find";"fvar_find";"lam_find";
   "letE_find";"limbs_eq";"lit_find";"lit_hash";"lit_match";"ls_find";
   "ls_match";"proj_find";"sort_find"].
Lemma readonly : readOnlyProgramb reader P = true.
Proof. vm_compute. reflexivity. Qed.

Definition tier_ok args := match args with
  | Const u :: _ => U u <? 2
  | _ => false
end.
Fixpoint clean c cmd := match cmd with
  | Skip | Assign _ _ | Return _ | Stop _ => true
  | Seq a b | Ite _ a b => clean c a && clean c b
  | Call _ f args => reader f || (String.eqb f (procedure c) && tier_ok args)
  | _ => false
end.
Definition checks c (p : program) := forallb (fun e =>
  negb (String.eqb (fst e) (intern c)) || clean c (body (snd e))) p.
Lemma checked c : Covered c -> checks c P = true.
Proof. destruct c;intros [A|A];try discriminate A;vm_compute;reflexivity. Qed.

Lemma accepts c p : checks c p = true ->
  forall fd, lookup p (intern c) = Some fd -> clean c (body fd) = true.
Proof.
  induction p as [|[key decl] rest IH]; intros Program fd Found; [discriminate|].
  cbn [checks forallb fst snd] in Program. apply andb_true_iff in Program as [Head Tail].
  cbn [lookup] in Found. destruct (String.eqb (intern c) key) eqn:Eq.
  - apply String.eqb_eq in Eq. subst key. injection Found as Same. subst fd.
    rewrite String.eqb_refl in Head. exact Head.
  - exact (IH Tail fd Found).
Qed.

Local Opaque AguaCheckerSourceProgram W U exec invoke.
Lemma argument args s values :
  tier_ok args = true -> evalArgs args s = Ok values ->
  exists u tail, values = u :: tail /\ U u < 2.
Proof.
  destruct args as [|e args];[discriminate|]. destruct e;try discriminate.
  cbn [tier_ok evalArgs evalE bind]. intros Small Run.
  destruct (evalArgs args s) as [tail|error]; [|discriminate].
  injection Run as Eq. subst values. eexists. exists tail.
  split; [reflexivity|apply Z.ltb_lt; exact Small].
Qed.

Lemma step_views c k cmd :
  Covered c -> clean c cmd = true -> forall s r t,
  step P (exec P k) cmd s = Ok (r,t) -> Stable (heap s) (heap t).
Proof.
  intro Allowed. induction cmd as
    [|x e|a i e|a i e|a IHa b IHb|test a IHa b IHb|test a IH| |es|xs f args
    |e|g e|a u i e|dest di source si n|dest di source si n|x source i e classes|a u i e];
    intros Safe s r t Run; cbn [clean] in Safe; try discriminate Safe; cbn [step] in Run.
  - injection Run as Signal End. subst t. exact (same _).
  - destruct (bind_ok Run) as [v [_ Result]]. injection Result as Signal End.
    subst t. exact (same _).
  - apply andb_true_iff in Safe as [A B].
    destruct (bind_ok Run) as [[signal mid] [First Rest]].
    pose proof (IHa A s signal mid First) as Before. destruct signal.
    + exact (trans _ _ _ Before (IHb B mid r t Rest)).
    + injection Rest as Signal End. subst t. exact Before.
    + injection Rest as Signal End. subst t. exact Before.
  - apply andb_true_iff in Safe as [A B].
    destruct (bind_ok Run) as [b0 [_ Branch]].
    destruct b0; [exact (IHa A s r t Branch)|exact (IHb B s r t Branch)].
  - destruct (bind_ok Run) as [v [_ Result]]. injection Result as Signal End.
    subst t. exact (same _).
  - destruct (bind_ok Run) as [values [Args Rest]].
    destruct (bind_ok Rest) as [[replies mid] [Call Result]].
    injection Result as Signal End. subst t. rewrite setLocs_heap.
    apply orb_true_iff in Safe as [Read|Push].
    + rewrite (read_only_call reader P k f values s replies mid
        (read_only_program_closed _ _ readonly) Read Call). exact (same _).
    + apply andb_true_iff in Push as [Name Tier]. apply String.eqb_eq in Name. subst f.
      destruct (argument _ _ _ Tier Args) as (u & tail & Eq & Small). subst values.
      exact (push_views c k u tail s replies mid Allowed Small Call).
  - destruct (bind_ok Run) as [v [_ Err]]. discriminate Err.
Qed.

Local Transparent invoke.
Theorem stable c k values s vs t :
  Covered c ->
  invoke P (exec P k) (intern c) values s = Ok (vs,t) ->
  Stable (heap s) (heap t).
Proof.
  intros Good Run. unfold invoke in Run.
  destruct (lookup P (intern c)) as [fd|] eqn:Found; [|discriminate].
  destruct (bind_ok Run) as [[r last] [Body Result]].
  injection Result as Replies End. subst t.
  destruct k as [|k]; [rewrite exec_zero in Body;discriminate Body|].
  rewrite exec_unroll in Body.
  exact (step_views c k (body fd) Good (accepts c _ (checked c Good) fd Found)
    (State (heap s) (localsInit values)) r last Body).
Qed.
End AguaLPendingWorkerInternerViews.
