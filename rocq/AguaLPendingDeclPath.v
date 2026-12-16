(** Locate the first loss of an old group on a successful check_decl
    execution. The enclosing source path is retained, including each
    condition, executed prefix and evaluated argument list. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLBce AguaLBceFacts
  AguaLBceLoads AguaLBceState AguaLBcePostContract AguaLBcePost AguaLInlineBody
  AguaLEnvRec AguaLEnvRecCi AguaLErecAllocMeaning
  AguaLPendingDecode AguaLPendingLoss AguaLPendingIndBlock AguaLPendingDeclSafe
  AguaCheckerSourceProgram AguaCheckerErecAlloc AguaCheckerErecCi AguaCheckerDlpCopy.
Import ListNotations X64Words AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLBcePostContract AguaLBcePost AguaLEnvRec AguaLErecAllocMeaning
  AguaLPendingDecode AguaLPendingLoss AguaLPendingDeclSafe.
Open Scope string_scope.
Open Scope nat_scope.
Unset Implicit Arguments.
Module AguaLPendingDeclPath.
Local Opaque AguaCheckerSourceProgram W U decVG.

Definition execute k := step AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k).
Definition call k := invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k).

Inductive Site (k : nat) (name : string) (args : list word) (start : state) : stmt -> state -> Prop :=
| site_call xs es : evalArgs es start = Ok args ->
    Site k name args start (Call xs name es) start
| site_first c d s : Site k name args start c s ->
    Site k name args start (Seq c d) s
| site_next c d s mid : execute k c s = Ok (Normal,mid) ->
    Site k name args start d mid -> Site k name args start (Seq c d) s
| site_then b c d s : evalC b s = Ok true ->
    Site k name args start c s -> Site k name args start (Ite b c d) s
| site_else b c d s : evalC b s = Ok false ->
    Site k name args start d s -> Site k name args start (Ite b c d) s.

Definition Broken m t g group := PoolSmall m /\ Reads m g group /\ ~ Reads t g group.

Definition Inside k c s g group :=
  exists name args start values after,
    Site k name args start c s /\ supported name (List.length args) = true /\
    call k name args start = Ok (values,after) /\
    Broken (heap start) (heap after) g group.

Lemma next_size k c s r t :
  PoolSmall (heap s) -> execute k c s = Ok (r,t) -> PoolSmall (heap t).
Proof.
  intros Size Run.
  destruct (post_sizes (@fsound_stepExec AguaCheckerSourceProgram k c s AguaLBce.empty
    r t Run (AguaLBceFacts.holds_empty s))) as [_ Length].
  unfold PoolSmall. rewrite Length. exact Size.
Qed.

Lemma lift_site k c s d t g group :
  (forall name args start, Site k name args start c s -> Site k name args start d t) ->
  Inside k c s g group -> Inside k d t g group.
Proof.
  intros Lift (name & args & start & values & after & Path & Rest).
  exists name,args,start,values,after. exact (conj (Lift _ _ _ Path) Rest).
Qed.

Lemma first_loss k c s r t g group :
  fits c = true -> execute k c s = Ok (r,t) ->
  Broken (heap s) (heap t) g group -> Inside k c s g group.
Proof.
  revert s r t.
  induction c as [|x e|a i e|a i e|c IHc d IHd|b c IHc d IHd|b c IHc|
    |es|xs f args|e|gg e|a tier i e|dest di source si n|dest di source si n|
    x source i e classes|a tier i e];
    intros s r t Safe Run [Size [Entry Missing]];
    cbn [fits] in Safe; try discriminate Safe; unfold execute in Run; cbn [step] in Run.
  - injection Run as Signal Final. subst t. contradiction.
  - destruct (bind_ok Run) as [v [Value Result]]. injection Result as Signal Final.
    subst t. exfalso. exact (Missing Entry).
  - apply Nat.eqb_eq in Safe. subst a.
    destruct (bind_ok Run) as [j [Index Rest]]. destruct (bind_ok Rest) as [v [Value Result]].
    destruct (bound j (words (heap s) (tier0 200))); [|discriminate].
    injection Result as Signal Final. subst t. exfalso. exact (Missing Entry).
  - apply andb_true_iff in Safe as [C D].
    destruct (bind_ok Run) as [[sig mid] [First Rest]].
    destruct (reads_dec (heap mid) g group) as [Good|Lost].
    + destruct sig.
      * apply (lift_site k d mid (Seq c d) s g group).
        -- intros name args start Path. exact (site_next k name args start c d s mid First Path).
        -- exact (IHd mid r t D Rest (conj (next_size k c s Normal mid Size First) (conj Good Missing))).
      * injection Rest as Signal Final. subst t. contradiction.
      * injection Rest as Signal Final. subst t. contradiction.
    + apply (lift_site k c s (Seq c d) s g group).
      * intros name args start Path. exact (site_first k name args start c d s Path).
      * exact (IHc s sig mid C First (conj Size (conj Entry Lost))).
  - apply andb_true_iff in Safe as [C D].
    destruct (bind_ok Run) as [yes [Test Branch]]. destruct yes.
    + apply (lift_site k c s (Ite b c d) s g group).
      * intros name args start Path. exact (site_then k name args start b c d s Test Path).
      * exact (IHc s r t C Branch (conj Size (conj Entry Missing))).
    + apply (lift_site k d s (Ite b c d) s g group).
      * intros name args start Path. exact (site_else k name args start b c d s Test Path).
      * exact (IHd s r t D Branch (conj Size (conj Entry Missing))).
  - destruct (bind_ok Run) as [vs [Values Result]]. injection Result as Signal Final.
    subst t. contradiction.
  - destruct (bind_ok Run) as [vs [Args Rest]]. destruct (bind_ok Rest) as [[rs mid] [Call Result]].
    injection Result as Signal Final. subst t. rewrite setLocs_heap in Missing.
    rewrite <- (@AguaLInlineBody.eval_args_length args s vs Args) in Safe.
    exists f,vs,s,rs,mid. split; [constructor; exact Args|].
    exact (conj Safe (conj Call (conj Size (conj Entry Missing)))).
  - destruct (bind_ok Run) as [v [Value Impossible]]. discriminate.
Qed.

Inductive Path (g : word) (group : ValueGroup) :
    nat -> string -> list word -> state -> list word -> state ->
    nat -> string -> list word -> state -> list word -> state -> Prop :=
| hit k name args s values t :
    residual name (List.length args) = true ->
    call k name args s = Ok (values,t) ->
    Broken (heap s) (heap t) g group ->
    Path g group k name args s values t k name args s values t
| descend k name args s values t fd child params start results after
    budget target actual first answer last :
    driver name = true -> lookup AguaCheckerSourceProgram name = Some fd ->
    call (Datatypes.S k) name args s = Ok (values,t) ->
    Broken (heap s) (heap t) g group ->
    Site k child params start (body fd) (State (heap s) (localsInit args)) ->
    Path g group k child params start results after budget target actual first answer last ->
    Path g group (Datatypes.S k) name args s values t budget target actual first answer last.

Definition Located fuel name args s values t g group :=
  exists k target actual first answer last,
    k <= fuel /\ residual target (List.length actual) = true /\
    call k target actual first = Ok (answer,last) /\
    Broken (heap first) (heap last) g group /\
    Path g group fuel name args s values t k target actual first answer last.

Lemma fresh_calls fuel name args s values t g group :
  ((String.eqb name "erec_ci" && Nat.eqb (List.length args) 2) ||
   (String.eqb name "ind_block_to_erec" && Nat.eqb (List.length args) 1)) = true ->
  call fuel name args s = Ok (values,t) ->
  Broken (heap s) (heap t) g group -> False.
Proof.
  intros Allowed Call [Size [Entry Missing]]. apply Missing.
  apply orb_true_iff in Allowed as [Ci|Block].
  - apply andb_true_iff in Ci as [Name N]. apply String.eqb_eq in Name. subst name.
    destruct args as [|i [|code [|x xs]]]; try discriminate N.
    destruct (AguaLEnvRecCi.invocation AguaCheckerSourceProgram fuel "erec_ci" "erec_alloc"
      "dlp_copy" i code s values t Size checker_erec_ci_lookup checker_erec_alloc_lookup
      checker_dlp_copy_lookup Call) as (ptr & _ & _ & Ext & _).
    exact (decVG_ext _ _ _ _ Ext Entry).
  - apply andb_true_iff in Block as [Name N]. apply String.eqb_eq in Name. subst name.
    destruct args as [|i [|x xs]]; try discriminate N.
    exact (decVG_ext _ _ _ _ (AguaLPendingIndBlock.extension fuel i s values t Size Call) Entry).
Qed.

Lemma locate fuel name args s values t g group :
  supported name (List.length args) = true ->
  call fuel name args s = Ok (values,t) ->
  Broken (heap s) (heap t) g group ->
  Located fuel name args s values t g group.
Proof.
  revert name args s values t.
  induction fuel as [|k IH]; intros name args s values t Safe Run Bad.
  - unfold call in Run.
    unfold invoke in Run. destruct (lookup AguaCheckerSourceProgram name); discriminate.
  - unfold supported in Safe.
    apply orb_true_iff in Safe as [Stable|Other].
    + destruct Bad as [_ [Entry Missing]]. exfalso. apply Missing.
      unfold Reads. rewrite (stable_pool name (Datatypes.S k) args s values t Stable Run).
      exact Entry.
    + apply orb_true_iff in Other as [Driver|More].
      * destruct (lookup AguaCheckerSourceProgram name) as [fd|] eqn:Lookup.
        -- destruct (@invoke_body AguaCheckerSourceProgram (exec AguaCheckerSourceProgram (Datatypes.S k))
             name fd args s values t Lookup Run)
             as (sig & u & Body & _ & Final).
           rewrite exec_unroll in Body.
           assert (AtBody : Broken (heap s) (heap u) g group).
           { rewrite Final in Bad. exact Bad. }
           destruct (first_loss k (body fd) (State (heap s) (localsInit args)) sig u g group
             (AguaLPendingDeclSafe.checked _ driver_safe _ _ Driver Lookup) Body AtBody)
             as (child & params & start & results & after & SiteAt & Good & Subcall & Loss).
           destruct (IH child params start results after Good Subcall Loss)
             as (budget & target & actual & first & answer & last &
                 Bound & Residual & Hit & Failure & Track).
           exists budget,target,actual,first,answer,last. split; [lia|].
           split; [exact Residual|]. split; [exact Hit|]. split; [exact Failure|].
           exact (descend g group k name args s values t fd child params start results after
             budget target actual first answer last Driver Lookup Run Bad SiteAt Track).
        -- unfold call, invoke in Run. rewrite Lookup in Run. discriminate.
      * apply orb_true_iff in More as [Residual|Known].
        -- exists (Datatypes.S k),name,args,s,values,t. split; [lia|].
           split; [exact Residual|]. split; [exact Run|]. split; [exact Bad|].
           exact (hit g group (Datatypes.S k) name args s values t Residual Run Bad).
        -- exfalso. exact (fresh_calls (Datatypes.S k) name args s values t g group Known Run Bad).
Qed.

Theorem check_loss fuel i v s values t g group :
  PoolSmall (heap s) ->
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel)
    "check_decl" [i;v] s = Ok (values,t) ->
  Reads (heap s) g group -> ~ Reads (heap t) g group ->
  Located fuel "check_decl" [i;v] s values t g group.
Proof.
  intros Small Run Entry Missing.
  exact (locate fuel "check_decl" [i;v] s values t g group eq_refl Run
    (conj Small (conj Entry Missing))).
Qed.
End AguaLPendingDeclPath.
Print Assumptions AguaLPendingDeclPath.check_loss.
