(** All pin functions outside the level parser either preserve the
    level stores or compose that effect with complete rom_level calls.
    The checks cover both tiers, hash arrays, generation, counts and
    all three metadata columns. The byte copy has its own effect lemma. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaLevelGraph AguaLArenaLevelStores AguaLArenaReadFrameStores
  AguaLRomPutExecution AguaLRomPoolMemory AguaLFrontStringLevelFrame
  AguaLPendingLevelLeaves AguaLPendingPinTrees
  AguaCheckerSourceProgram AguaLInlineBody AguaLPendingPinPool
  AguaLPendingLevelZero AguaLPendingLevelSucc AguaLPendingLevelParam
  AguaLPendingLevelMax AguaLPendingLevelIMax.
Import ListNotations X64Words AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaLevelGraph AguaLArenaLevelStores AguaLArenaReadFrameStores
  AguaLRomPutExecution AguaLRomPoolMemory AguaLFrontStringLevelFrame
  AguaLPendingLevelLeaves AguaLPendingPinTrees.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingPinWatch.
Local Notation P := AguaCheckerSourceProgram.

Definition quiet f := existsb (String.eqb f)
   ["app_find";"app_push";"bvar_find";"bvar_push";
    "const_find";"const_push";"der_b";"erec_alloc";
    "forall_find";"forall_push";"fvar_find";"fvar_push";
    "imax_find";"intern_app";"intern_bvar";"intern_const";
    "intern_forall";"intern_fvar";"intern_lam";"intern_letE";
    "intern_lit";"intern_ls";"intern_nanon";"intern_nnum";
    "intern_nstr";"intern_proj";"intern_sort";"lam_find";
    "lam_push";"letE_find";"letE_push";"limbs_eq";
    "lit_find";"lit_hash";"lit_match";"lit_push";
    "ls_find";"ls_match";"ls_push";"max_find";
    "memo_get";"memo_push";"mk_app";"mk_forall";
    "mk_lam";"mk_let";"mk_proj";"nanon_find";
    "nanon_push";"nnum_find";"nnum_push";"nstr_find";
    "nstr_match";"nstr_push";"param_find";"proj_find";
    "proj_push";"rom_ex_ref";"rom_lit";"rom_name";
    "rom_u64";"rset_clear";"rset_find";"rset_put";
    "sort_find";"sort_push";"stk_pool";"stk_push";
    "succ_find";"zero_find"].

Definition reader f := existsb (String.eqb f)
   ["intern_all_pins";"intern_pin_sets";"rom_ex_leaf";"rom_ex_one";
    "rom_ex_two";"rom_expr";"rom_exprs_to";"rom_items";
    "rom_levels";"rom_lists_to";"rom_lvls_go";"rom_pins_to";
    "rom_sets_to";"rom_tpairs_to";"rom_tpins_to"].

Definition free (deep:bool) f := quiet f || (deep && reader f).
Definition special (deep:bool) f args :=
  (String.eqb f "rom_put" && Nat.eqb (List.length (args : list expr)) 2) ||
  (deep && String.eqb f "rom_level").
Definition watches := [AguaLPendingLevelZero.rules;AguaLPendingLevelSucc.rules;
  AguaLPendingLevelMax.rules;AguaLPendingLevelIMax.rules;AguaLPendingLevelParam.rules].
Definition write c := forallb (fun w => accepts w c) watches.
Fixpoint checkStmt deep c :=
  match c with
  | Skip | Assign _ _ | Break | Return _ | Stop _ => true
  | St64 _ _ _ | St64T _ _ _ _ | St32T _ _ _ _ => write c
  | Seq a b | Ite _ a b => checkStmt deep a && checkStmt deep b
  | While _ a => checkStmt deep a
  | Call _ f args => free deep f || special deep f args
  | _ => false
  end.
Definition checked (p:program) deep :=
  forallb (fun e => negb (free deep (fst e)) || checkStmt deep (body (snd e))) p.

Lemma verified deep : checked P deep = true.
Proof. destruct deep; vm_compute; reflexivity. Qed.

Lemma closed p deep : checked p deep = true -> forall owner fd,
  lookup p owner = Some fd -> free deep owner = true -> checkStmt deep (body fd) = true.
Proof.
  induction p as [|[key decl] rest IH]; intros Program owner fd Lookup Yes; [discriminate|].
  cbn [checked forallb fst snd] in Program. apply andb_true_iff in Program as [Head Tail].
  cbn [lookup] in Lookup. destruct (String.eqb owner key) eqn:E.
  - apply String.eqb_eq in E. subst owner. injection Lookup as Same. subst fd.
    rewrite Yes in Head. exact Head.
  - exact (IH Tail owner fd Lookup Yes).
Qed.

Definition Same m t := forall g, LevelStores g m -> LevelStores g t.
Lemma transport m t : (forall w, In w watches -> Still w m t) -> Same m t.
Proof.
  intros Kept g [Z [S [M [I A]]]].
  destruct (Kept AguaLPendingLevelZero.rules ltac:(left;reflexivity)) as [FZ _].
  destruct (Kept AguaLPendingLevelSucc.rules ltac:(right;left;reflexivity)) as [FS CS].
  destruct (Kept AguaLPendingLevelMax.rules ltac:(right;right;left;reflexivity)) as [FM CM].
  destruct (Kept AguaLPendingLevelIMax.rules ltac:(right;right;right;left;reflexivity)) as [FI CI].
  destruct (Kept AguaLPendingLevelParam.rules ltac:(right;right;right;right;left;reflexivity)) as [FA _].
  split; [eapply read_framed_nullary_store; [exact FZ|exact Z]|].
  split; [eapply read_framed_word_column; [exact FS|exact CS|exact S]|].
  split; [eapply read_framed_packed_column; [exact FM|exact CM|exact M]|].
  split; [eapply read_framed_packed_column; [exact FI|exact CI|exact I]|].
  eapply read_framed_word_store; [exact FA|exact A].
Qed.

Local Opaque AguaCheckerSourceProgram W U set64.
Lemma at_store s a i e j v :
  write (St64 a i e) = true -> evalE i s = Ok j -> Same (heap s) (set64 (heap s) (tier0 a) j v).
Proof.
  intros Checked Index. apply transport. intros w InList.
  unfold write in Checked. apply forallb_forall with (x:=w) in Checked; [|exact InList].
  exact (plain w s a i j v Checked Index).
Qed.

Lemma at_tier m a u i e (b : bool) j v :
  write (if b then St64T a u i e else St32T a u i e) = true ->
  forall value, Same m (set64 m (tierA a value) j v).
Proof.
  intros Checked value. apply transport. intros w InList.
  unfold write in Checked. apply forallb_forall with (x:=w) in Checked; [|exact InList].
  destruct b; exact (tier w a value m j v Checked).
Qed.

Lemma put k s a b vs t :
  invoke P (exec P k) "rom_put" [a;b] s = Ok (vs,t) -> Same (heap s) (heap t).
Proof.
  intro Run. destruct (rom_put_invoke _ _ _ _ _ _ _ _ _ AguaLPendingPinPool.put_code Run)
    as (_ & _ & Last & _).
  rewrite Last. intro g. apply string_level_stores. apply rom_pool_write_frame.
Qed.

Section Movement.
Variable deep : bool.
Variable Keeps : mem -> mem -> Prop.
Hypothesis basic : forall m t, Same m t -> Keeps m t.
Hypothesis comp : forall m t u, Keeps m t -> Keeps t u -> Keeps m u.
Hypothesis level : forall k xs s vs t,
  deep = true ->
  invoke P (exec P k) "rom_level" xs s = Ok (vs,t) -> Keeps (heap s) (heap t).
Lemma initial m : Keeps m m.
Proof. exact (basic m m (fun _ H => H)). Qed.

Definition Sound k := forall c s r t, checkStmt deep c = true ->
  exec P k c s = Ok (r,t) -> Keeps (heap s) (heap t).
Lemma call k f args s vs t : Sound k -> free deep f = true ->
  invoke P (exec P k) f args s = Ok (vs,t) ->
  Keeps (heap s) (heap t).
Proof.
  intros Step Allowed Run. unfold invoke in Run.
  destruct (lookup P f) as [fd|] eqn:Lookup; [|discriminate].
  destruct (bind_ok Run) as [[r u] [Body Result]]. injection Result as Out Last. subst t.
  exact (Step _ _ _ _ (closed P deep (verified deep) _ _ Lookup Allowed) Body).
Qed.

Lemma next k : Sound k -> forall c s r t, checkStmt deep c = true ->
  step P (exec P k) c s = Ok (r,t) -> Keeps (heap s) (heap t).
Proof.
  intros IH c.
  induction c as [|x e|a i e|a i e|c IHc d IHd|b c IHc d IHd|b c IHc|
    |es|xs f args|e|g e|a u i e|dest di src si n|dest di src si n|x src i e classes|a u i e];
    intros s r t Safe Run; cbn [checkStmt] in Safe; try discriminate Safe; cbn [step] in Run.
  - injection Run as Signal Last. subst t. apply initial.
  - destruct (bind_ok Run) as [v [_ Result]]. injection Result as Signal Last. subst t. apply initial.
  - destruct (bind_ok Run) as [j [Index Rest]]. destruct (bind_ok Rest) as [v [_ Result]].
    destruct (bound j (words (heap s) (tier0 a))); [|discriminate Result].
    injection Result as Signal Last. subst t.
    apply basic. exact (at_store s a i e j v Safe Index).
  - apply andb_true_iff in Safe as [C D]. destruct (bind_ok Run) as [[sig mid] [First Rest]].
    pose proof (IHc _ _ _ C First) as Keep. destruct sig.
    + exact (comp _ _ _ Keep (IHd _ _ _ D Rest)).
    + injection Rest as Signal Last. subst t. exact Keep.
    + injection Rest as Signal Last. subst t. exact Keep.
  - apply andb_true_iff in Safe as [C D]. destruct (bind_ok Run) as [value [_ Branch]].
    destruct value; [exact (IHc _ _ _ C Branch)|exact (IHd _ _ _ D Branch)].
  - destruct (bind_ok Run) as [value [_ Branch]]. destruct value.
    + destruct (bind_ok Branch) as [[sig mid] [Body Rest]]. pose proof (IHc _ _ _ Safe Body) as Keep.
      destruct sig.
      * exact (comp _ _ _ Keep (IH (While b c) mid r t Safe Rest)).
      * injection Rest as Signal Last. subst t. exact Keep.
      * injection Rest as Signal Last. subst t. exact Keep.
    + injection Branch as Signal Last. subst t. apply initial.
  - injection Run as Signal Last. subst t. apply initial.
  - destruct (bind_ok Run) as [vs [_ Result]]. injection Result as Signal Last. subst t. apply initial.
  - destruct (bind_ok Run) as [vs [Args Rest]]. destruct (bind_ok Rest) as [[rs mid] [Call Result]].
    injection Result as Signal Last. subst t. rewrite setLocs_heap. apply orb_true_iff in Safe as [Good|Other].
    + exact (call _ _ _ _ _ _ IH Good Call).
    + apply orb_true_iff in Other as [Copy|Read].
      * apply andb_true_iff in Copy as [Name Accepted]. apply String.eqb_eq in Name. subst f.
        apply Nat.eqb_eq in Accepted.
        rewrite <- (@AguaLInlineBody.eval_args_length _ _ _ Args) in Accepted.
        destruct vs as [|a [|b [|extra rest]]]; try discriminate Accepted.
        exact (basic _ _ (put _ _ _ _ _ _ Call)).
      * apply andb_true_iff in Read as [Deep Name]. apply String.eqb_eq in Name. subst f.
        exact (level _ _ _ _ _ Deep Call).
  - destruct (bind_ok Run) as [v [_ Fail]]. discriminate Fail.
  - destruct (bind_ok Run) as [w [_ Rest0]]. destruct (bind_ok Rest0) as [j [_ Rest1]].
    destruct (bind_ok Rest1) as [v [_ Result]].
    destruct (bound j (words (heap s) (tierA a w))); [|discriminate Result].
    injection Result as Signal Last. subst t. apply basic.
    exact (at_tier _ a u i e true j v Safe w).
  - destruct (bind_ok Run) as [w [_ Rest0]]. destruct (bind_ok Rest0) as [j [_ Rest1]].
    destruct (bind_ok Rest1) as [v [_ Result]].
    destruct ((U j / 2 <? Z.of_nat (List.length (words (heap s) (tierA a w))))%Z);
      [|discriminate Result].
    injection Result as Signal Last. subst t. apply basic. cbn [setHeap heap]. unfold set32.
    exact (at_tier (heap s) a u i e false (W (U j/2))
      (setHalf32 (getD (W 0) (words (heap s) (tierA a w)) (U (W (U j/2)))) j v) Safe w).
Qed.
Lemma sound k : Sound k.
Proof.
  induction k as [|k IH]; intros c s r t Safe Run; [discriminate Run|].
  rewrite exec_unroll in Run. exact (next k IH _ _ _ _ Safe Run).
Qed.
Theorem effect k f args s vs t : free deep f = true ->
  invoke P (exec P k) f args s = Ok (vs,t) -> Keeps (heap s) (heap t).
Proof. exact (call k f args s vs t (sound k)). Qed.
End Movement.

Lemma keep k f args s vs t : quiet f = true ->
  invoke P (exec P k) f args s = Ok (vs,t) -> Same (heap s) (heap t).
Proof.
  intros Yes Run. refine (effect false Same (fun _ _ H => H)
    (fun m t u A B g H => B g (A g H)) _ k f args s vs t _ Run).
  - intros n xs a ws b Bad. discriminate Bad.
  - unfold free. rewrite Yes. reflexivity.
Qed.
End AguaLPendingPinWatch.
Print Assumptions AguaLPendingPinWatch.verified AguaLPendingPinWatch.keep
  AguaLPendingPinWatch.effect.
