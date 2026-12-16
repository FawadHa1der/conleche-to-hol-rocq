(** The recursive promotion may allocate a persistent name via
    pi_nstr, pool_copy0 and pool_alloc0. The cursor itself may move.
    Its selected tier is invariant on successful calls. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLBceLoads AguaLBceState AguaLInlineBody
  AguaLBce AguaLBceFacts AguaLBcePostContract AguaLBcePost
  AguaLArenaPool AguaLArenaPoolAlloc0 AguaLArenaScratchResetPoolLaws
  AguaLArenaMemory AguaLArenaWriteRecordValue AguaLProtectedControlCell
  AguaLPendingSliceBypass AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLBceLoads AguaLBceState
  AguaLBceFacts AguaLBcePostContract AguaLBcePost
  AguaLArenaPool AguaLArenaPoolAlloc0 AguaLArenaScratchResetPoolLaws
  AguaLArenaMemory AguaLArenaWriteRecordValue AguaLProtectedControlCell.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingSlicePoolTier.
Local Notation P := AguaCheckerSourceProgram.
Definition selected name := existsb (String.eqb name)
  ["imax_find";"imax_push";"intern_imax";"intern_max";
   "intern_nanon";"intern_nnum";"intern_nstr";"intern_param";
   "intern_succ";"intern_zero";"limbs_eq";"lit_hash";
   "lv_node";"max_find";"max_push";"nanon_find";
   "nanon_push";"nnum_find";"nnum_push";"nstr_find";
   "nstr_match";"nstr_push";"param_find";"param_push";
   "pi_imax";"pi_max";"pi_nanon";"pi_nnum";
   "pi_nstr";"pi_param";"pi_succ";"pi_zero";
   "pl_arm";"pl_find";"pl_put";"pn_arm";
   "pn_find";"pn_put";"pool_copy0";"promote_l";
   "promote_l_pool";"promote_n";"succ_find";"succ_push";
   "zero_find";"zero_push"].
Definition allowed name (args : list expr) :=
  selected name || (String.eqb name "pool_alloc0" && Nat.eqb (List.length args) 1).
Fixpoint safe c :=
  match c with
  | Seq a b | Ite _ a b => safe a && safe b
  | While _ a => safe a
  | Call _ f args => allowed f args
  | _ => controlSafeb (W 0) (fun _ => false) c
  end.
Definition checked (p : program) :=
  forallb (fun e => negb (selected (fst e)) || safe (body (snd e))) p.
Lemma check : checked P = true.
Proof. vm_compute. reflexivity. Qed.
Lemma found p : checked p = true -> forall f fd,
  lookup p f = Some fd -> selected f = true -> safe (body fd) = true.
Proof.
  induction p as [|[name code] rest IH]; intros Check f fd Find Pick;[discriminate|].
  cbn [checked forallb fst snd] in Check. apply andb_true_iff in Check as [Head Tail].
  cbn [lookup] in Find. destruct (String.eqb f name) eqn:Eqn.
  - apply String.eqb_eq in Eqn. subst name. injection Find as Eq. subst fd.
    rewrite Pick in Head. exact Head.
  - exact (IH Tail _ _ Find Pick).
Qed.
Local Opaque AguaCheckerSourceProgram W U add X64Words.eqb set64.
Definition tag s := poolTier (poolTop (heap s)).
Lemma sizes k c s sig t :
  step P (exec P k) c s = Ok (sig,t) -> PoolSmall (heap t) -> PoolSmall (heap s).
Proof.
  intros Run Small.
  pose proof (proj2 (post_sizes (@fsound_stepExec P k c s AguaLBce.empty sig t
    Run (holds_empty s)))) as Sizes.
  unfold PoolSmall in Small. rewrite !Sizes in Small. exact Small.
Qed.
Lemma alloc k n s vs t :
  invoke P (exec P k) "pool_alloc0" [n] s = Ok (vs,t) ->
  PoolSmall (heap s) -> tag t = tag s.
Proof.
  intros Run Small.
  assert (Code : lookup P "pool_alloc0" = Some exactPoolAlloc0).
  { rewrite pool_alloc0_literal. exact AguaLPendingSliceBypass.allocCode. }
  destruct (pool_alloc0_success _ _ _ _ _ _ _ Code Run) as [_ Facts].
  pose proof (proj2 (proj2 (proj2 (pool_alloc0_geometry _ _ _ _ Small Facts)))) as Limit.
  apply (proj2 (scratch_pool_low_iff _)) in Limit. apply X64Words.eqb_spec in Limit.
  pose proof (alloc0_store_bound _ _ _ _ Facts) as Bound.
  unfold tag. rewrite (alloc0_memory _ _ _ _ Facts).
  unfold alloc0Mem,alloc0Header. unfold alloc0Header in Bound.
  destruct (alloc0Low (poolTop (heap s))) eqn:Low.
  - unfold alloc0Low in Low. apply X64Words.eqb_spec in Low. rewrite Low.
    unfold poolTop at 1. rewrite read_word_here by exact Bound. exact Limit.
  - unfold poolTop. rewrite read_word_set64_other by discriminate. reflexivity.
Qed.
Lemma plain k c s sig t :
  controlSafeb (W 0) (fun _ => false) c = true ->
  step P (exec P k) c s = Ok (sig,t) -> tag t = tag s.
Proof.
  intros Good Run. rewrite <- exec_unroll in Run.
  exact (f_equal poolTier (exec_control_preserved (W 0) (fun _ => false) P (Datatypes.S k)
    ltac:(intros name fd Impossible;discriminate) c s sig t Good Run)).
Qed.
Definition Prefix k :=
  forall c s sig t, safe c = true -> exec P k c s = Ok (sig,t) ->
    PoolSmall (heap t) -> tag t = tag s.
Lemma next k : Prefix k -> Prefix (Datatypes.S k).
Proof.
  intros IH c. induction c as
    [|x e|a j e|a j e|c IHc d IHd|b c IHc d IHd|b c IHc|
     |es|xs f args|e|g e|a tier j e|dest di source si n|dest di source si n|
     x source j e classes|a tier j e];
    intros s r t Safe Run Small;
    rewrite exec_unroll in Run; cbn [safe] in Safe;
    try match type of Run with
      | step _ _ ?code _ = _ => exact (plain k code s r t Safe Run)
    end.
  - apply andb_true_iff in Safe as [A B]. cbn [step] in Run.
    destruct (bind_ok Run) as [[flag mid] [One Rest]]. destruct flag.
    + change (step P (exec P k) d mid = Ok (r,t)) in Rest.
      exact (eq_trans (IHd mid r t B Rest Small)
        (IHc s Normal mid A One (sizes _ _ _ _ _ Rest Small))).
    + injection Rest as Signal Last. subst t. exact (IHc _ _ _ A One Small).
    + injection Rest as Signal Last. subst t. exact (IHc _ _ _ A One Small).
  - apply andb_true_iff in Safe as [A B]. cbn [step] in Run.
    destruct (bind_ok Run) as [value [Test Result]]. destruct value.
    + exact (IHc _ _ _ A Result Small).
    + exact (IHd _ _ _ B Result Small).
  - cbn [step] in Run.
    destruct (bind_ok Run) as [value [Test Result]]. destruct value.
    + destruct (bind_ok Result) as [[flag mid] [Body Rest]]. destruct flag.
      * change (exec P k (While b c) mid = Ok (r,t)) in Rest.
        pose proof (proj2 (post_sizes (@fsound_exec P k _ _ AguaLBce.empty _ _
          Rest (holds_empty mid)))) as Sizes.
        refine (eq_trans (IH (While b c) mid r t Safe Rest Small) (IHc _ _ _ Safe Body _)).
        unfold PoolSmall in Small. rewrite !Sizes in Small. exact Small.
      * injection Rest as Signal Last. subst t. exact (IHc _ _ _ Safe Body Small).
      * injection Rest as Signal Last. subst t. exact (IHc _ _ _ Safe Body Small).
    + injection Result as Signal Last. subst t. reflexivity.
  - pose proof (sizes _ _ _ _ _ Run Small) as Before.
    cbn [step] in Run. destruct (bind_ok Run) as [values [Args Rest]].
    destruct (bind_ok Rest) as [[replies mid] [Call Result]].
    injection Result as Signal Last. subst t. rewrite setLocs_heap in Small.
    assert (Eq : tag (setLocs mid xs replies) = tag mid).
    { unfold tag. rewrite setLocs_heap. reflexivity. }
    rewrite Eq. unfold allowed in Safe. apply orb_true_iff in Safe as [Main|Alloc].
    + unfold invoke in Call. destruct (lookup P f) as [fd|] eqn:Find; [|discriminate].
      destruct (bind_ok Call) as [[sig last] [Body Final]]. injection Final as Vs Done. subst mid.
      exact (IH (body fd) _ _ _ (found _ check _ _ Find Main) Body Small).
    + apply andb_true_iff in Alloc as [Name Count]. apply String.eqb_eq in Name. subst f.
      rewrite <- (@AguaLInlineBody.eval_args_length args s values Args) in Count.
      destruct values as [|n [|extra rest]];try discriminate Count.
      exact (alloc k n s replies mid Call Before).
Qed.
Lemma sound k : Prefix k.
Proof. induction k as [|k IH];[intros c s sig t _ Run;discriminate|exact (next k IH)]. Qed.
Theorem promote k outputs args s t :
  step P (exec P k) (Call outputs "promote_l_pool" args) s = Ok (Normal,t) ->
  PoolSmall (heap t) -> tag t = tag s.
Proof.
  intros Run Small.
  exact (sound (Datatypes.S k) (Call outputs "promote_l_pool" args) s Normal t
    eq_refl Run Small).
Qed.
End AguaLPendingSlicePoolTier.
