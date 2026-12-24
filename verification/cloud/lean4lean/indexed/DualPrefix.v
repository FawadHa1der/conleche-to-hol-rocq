(** Carry both generated computations over an old declaration prefix. *)
From Stdlib Require Import List Bool Arith Lia.
From LeanPort Require Import Syntax Checker Declarations InductiveUtils Inductive
  SemanticModel DeclarativeTyping TypingLemmas PatternConfluence EnvDeclTheory.
From Joint Require Import Generated Prefix PureMoreTrace PureMoreTransport
  BlockWeakening SingletonBridge IotaBridge LimitDecl LimitTelescope LimitDependent
  LimitRaised LimitProject LimitGate DualOpen.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition available env :=
  forallb (fun n => match find_decl n env with None => true | _ => false end)
    [nameB;nameL;nameR;nameF].

Definition fresh_names env :=
  find_decl nameB env = None /\ find_decl nameL env = None /\
  find_decl nameR env = None /\ find_decl nameF env = None.

Lemma available_iff env : available env = true <-> fresh_names env.
Proof.
  unfold available, fresh_names. cbn [forallb].
  destruct (find_decl nameB env), (find_decl nameL env), (find_decl nameR env),
    (find_decl nameF env); cbn; intuition discriminate.
Qed.

Lemma checked_family n env :
  find_decl nameB env = None ->
  check_inductive_types [specB] n env [alpha] [] None initial_ind_state =
  if 2 <=? n then Accept ([checked], snd opened) else Decline OutOfFuel.
Proof.
  intro o. cbn [check_inductive_types specB spec_decl indB decl_name].
  unfold check_header. rewrite o. destruct n as [|[|n]]; reflexivity.
Qed.

Lemma checked_ctor n env :
  find_decl nameL env = None -> find_decl nameR env = None ->
  check_all_ctors [checked] n (indB :: env) [alpha] stats (snd opened) =
  if 2 <=? n then Accept ([ctorL;ctorR], snd opened) else Decline OutOfFuel.
Proof.
  intros l r. cbn [check_all_ctors check_ctors checked checked_spec specB spec_ctors
    ctorL ctorR LimitGate.ctor decl_name].
  unfold check_header.
  change (find_decl nameL (indB :: env)) with (find_decl nameL env).
  change (find_decl nameR (indB :: env)) with (find_decl nameR env).
  rewrite l, r. destruct n as [|[|n]]; reflexivity.
Qed.

Theorem generated n env :
  derive_inductive n env [alpha] 0 [specB] =
  if available env then build n else Reject DuplicateDeclaration.
Proof.
  unfold derive_inductive.
  cbn [map flat_map app ind_names all_ctor_names specB spec_decl spec_ctors
    decl_name indB ctorL ctorR LimitGate.ctor].
  change (rec_name nameB) with nameF.
  fold (available env).
  destruct (available env) eqn:q; [|reflexivity].
  apply available_iff in q as [o [l [r _]]].
  cbn [open_parameters Syntax.bind].
  rewrite (checked_family n o).
  destruct (2 <=? n) eqn:enough.
  - cbn [Syntax.bind map app].
    change (Build_ind_stats [] [checked] [nameB] [LParam alpha] (checked_level checked)
      (match decl_kind_of indB with DInductive i => ind_is_unsafe i | _ => false end)
      (snd opened)) with stats.
    rewrite (proj1 (proj2 (checked_headers 0))).
    rewrite (checked_ctor n l r).
    destruct n as [|[|n]]; reflexivity.
  - rewrite LimitGate.generated. now rewrite enough.
Qed.
Theorem recursors_forced n env recs ds :
  admit_inductive n env [indB] [ctorL;ctorR] recs = Accept ds ->
  fresh_names env /\ 2 <= n /\ ds = block ++ env.
Proof.
  intro h. destruct (generated_only h) as [d [rest [i [sp [out [e [a [b [c [_ ->]]]]]]]]]].
  injection e as <- <-. cbn [decl_kind_of indB] in a. injection a as <-.
  change (Accept [specB] = Accept sp) in b. injection b as <-.
  change (derive_inductive n env [alpha] 0 [specB] = Accept out) in c.
  rewrite generated in c. destruct (available env) eqn:q; [|discriminate].
  split; [now apply available_iff|].
  rewrite LimitGate.generated in c. destruct (2 <=? n) eqn:ok; [|discriminate].
  injection c as <-. split; [now apply Nat.leb_le|reflexivity].
Qed.

Lemma proposals_free n base env recs ds :
  admit_inductive n base [indB] [ctorL;ctorR] recs = Accept ds ->
  fresh_names env ->
  free_list env ([indB] ++ [ctorL;ctorR] ++ recs) = true.
Proof.
  intros h fresh.
  destruct (recursors_forced h) as [_ [_ result]].
  destruct (generated_only h) as [d [rest [i [sp [out [_ [_ [_ [_ [ok ->]]]]]]]]]].
  apply app_inv_tail in result. subst out.
  eapply verified_free; [exact ok|].
  destruct fresh as [o [l [r f]]]. unfold free_list, unused.
  cbn [ind_names map block small recAt recursor ctorL ctorR LimitGate.ctor indB decl_name forallb].
  now rewrite f, r, l, o.
Qed.

Lemma replay n env recs ds :
  fresh_names env ->
  free_list env ([indB] ++ [ctorL;ctorR] ++ recs) = true ->
  (admit_inductive n env [indB] [ctorL;ctorR] recs = Accept (ds ++ env) <->
   admit_inductive n [] [indB] [ctorL;ctorR] recs = Accept ds).
Proof.
  intros fresh free. unfold admit_inductive. rewrite (prepare_same free).
  destruct (prepare_inductive [] [indB] [ctorL;ctorR] recs)
    as [p| |] eqn:prep; try solve [split; discriminate].
  destruct (prepare_success prep) as [d [rest [i [sp [e [a [b ->]]]]]]].
  injection e as <- <-. cbn [decl_kind_of indB] in a. injection a as <-.
  change (Accept [specB] = Accept sp) in b. injection b as <-.
  cbn [Syntax.bind decl_params indB ind_num_params existsb decl_kind_of ind_num_nested Nat.eqb negb orb].
  rewrite generated, (proj2 (available_iff _) fresh).
  change (derive_inductive n [] [alpha] 0 [specB]) with (build n).
  destruct (build n) as [out| |]; try solve [split; discriminate].
  cbn [Syntax.bind].
  destruct (verify_members ([indB] ++ [ctorL;ctorR] ++ recs) out)
    as [[]| |]; cbn [Syntax.bind]; try solve [split; discriminate].
  rewrite app_nil_r. split.
  - injection 1 as eq. f_equal. now apply app_inv_tail in eq.
  - injection 1 as ->. reflexivity.
Qed.

(** Compare successful admissions only. A malformed proposal may be
    rejected earlier when it collides with an old declaration. *)
Theorem transport n env recs ds :
  admit_inductive n env [indB] [ctorL;ctorR] recs = Accept ds <->
  fresh_names env /\
  admit_inductive n [] [indB] [ctorL;ctorR] recs = Accept block /\
  ds = block ++ env.
Proof.
  split.
  - intro h. destruct (recursors_forced h) as [fresh [_ ->]].
    split; [exact fresh|]. split; [|reflexivity].
    apply (proj1 (@replay n env recs block fresh (proposals_free h fresh))). exact h.
  - intros [fresh [h ->]].
    apply (proj2 (@replay n env recs block fresh (proposals_free h fresh))). exact h.
Qed.


Theorem one_recursor n env recs ds :
  admit_inductive n env [indB] [ctorL;ctorR] recs = Accept ds ->
  exists d, recs = [d] /\ verify_rec_metadata d small = Accept tt.
Proof.
  intro h. destruct (proj1 (transport _ _ _ _) h) as [_ [ok _]].
  destruct (submitted_small ok) as [d [p [e [_ [_ [_ x]]]]]]. now exists d.
Qed.

Lemma safe_step A F : VEnvWF A -> DefEqInjectivity A ->
  venv_add_induct A (decl VLZero) = Some F ->
  VDeclWF A (VDInduct (decl VLZero)) F /\ DefEqInjectivity F.
Proof.
  intros wf inj add.
  pose proof (@VDeclWF_induct A F _
    (independent_block (@declaration_wf VLZero I) add) add) as step.
  split; [exact step|].
  apply (scheduled_declaration wf inj step).
  apply (derivable_schedule step eq_refl). apply (proof_equations_ok wf step).
  intros M N D a1 b c df hd.
  pose proof (venv_add_const_vals_ordered c) as ord.
  assert (h : Base D).
  { constructor; apply (venv_ord_const ord).
    - apply (venv_ord_const (venv_add_const_vals_ordered b)).
      exact (@venv_add_const_vals_constants A [bVal] M a1 bVal (or_introl eq_refl)).
    - exact (@venv_add_const_vals_constants M [lVal;rVal] N b lVal (or_introl eq_refl)).
    - exact (@venv_add_const_vals_constants M [lVal;rVal] N b rVal
        (or_intror (or_introl eq_refl))). }
  assert (good : forall T, VHasType D 1 G T (VSort VLZero) ->
      VHasType D 1 [] (LimitTelescope.prod VLZero T) (VSort VLZero)).
  { intros T ty. eapply VDF_defeqDF; [|exact (VHasType_forallE (@tm D VLZero h I)
        (VHasType_forallE (tleft h) (VHasType_forallE (tright h) ty)))].
    apply VDF_sortDF; [cbn; repeat split; lia|exact I|intro; reflexivity]. }
  assert (m : VHasType D 1 G (VBVar 2) (LimitTelescope.motive VLZero)).
  { apply VDF_bvar. exact (VLookupSucc LimitTelescope.atR (VLookupSucc LimitTelescope.atL
      (VLookupZero (LimitTelescope.motive VLZero) []))). }
  destruct hd as [<-|[<-|[]]].
  - exact (good _ (VHasType_app (VHasType_app m (tp _)) (tl h _))).
  - exact (good _ (VHasType_app (VHasType_app m (tq _)) (tr h _))).
Qed.

Lemma extend_names prior A F :
  same_names prior A -> venv_add_induct A (decl VLZero) = Some F ->
  same_names (block ++ prior) F /\
  (forall df, venv_defeqs F df <-> In df (vid_iotas (decl VLZero)) \/ venv_defeqs A df).
Proof.
  intros both add. pose proof (added_fresh add) as fr.
  assert (b : venv_constants A nameB = None) by exact (fr _ (or_introl eq_refl)).
  assert (l : venv_constants A nameL = None) by exact (fr _ (or_intror (or_introl eq_refl))).
  assert (r : venv_constants A nameR = None)
    by exact (fr _ (or_intror (or_intror (or_introl eq_refl)))).
  assert (f : venv_constants A nameF = None)
    by exact (fr _ (or_intror (or_intror (or_intror (or_introl eq_refl))))).
  unfold venv_add_induct in add. cbn in add. unfold venv_add_const in add.
  rewrite b in add. cbn in add. rewrite l in add. cbn in add.
  rewrite r in add. cbn in add. rewrite f in add.
  injection add as <-. split; [|intro df; cbn; intuition congruence].
  intro n. cbn. destruct (name_eqb n nameF), (name_eqb n nameR),
    (name_eqb n nameL), (name_eqb n nameB); try solve [split;discriminate]. apply both.
Qed.

Theorem bridge n prior A trace recs ds :
  VEnvDeclsWF trace A -> DefEqInjectivity A -> same_names prior A ->
  admit_inductive n prior [indB] [ctorL;ctorR] recs = Accept ds ->
  exists F,
    ds = block ++ prior /\ project (firstn 4 ds) = Some (decl VLZero) /\
    venv_add_induct A (decl VLZero) = Some F /\
    VEnvDeclsWF (VDInduct (decl VLZero) :: trace) F /\ sound F /\
    same_names ds F /\ VCtxWF F 1 G /\
    forall b, VIsDefEq F 1 G (X b b) (Y b) (Z b b) /\
      forall k,
      whnf (3+k) ds [alpha] locals (redex b) = Accept (reduct b) /\
      infer (2+k) ds [alpha] locals (redex b) = Accept (output b) /\
      infer (1+k) ds [alpha] locals (reduct b) = Accept (output b) /\
      check_defeq (3+k) ds [alpha] locals (redex b) (reduct b) = Accept tt.
Proof.
  intros hist inj names ok.
  destruct (recursors_forced ok) as [[b [l [r f]]] [_ ->]].
  assert (fresh : fresh_block A (decl VLZero)).
  { intros cv [<-|[<-|[<-|[<-|[]]]]];
    [exact (proj1 (names _) b)|exact (proj1 (names _) l)|
     exact (proj1 (names _) r)|exact (proj1 (names _) f)]. }
  assert (ord : venv_ordered venv_empty A) by (split;cbn;intros;[discriminate|contradiction]).
  destruct (exists_addInduct (proj1 (block_weakening ord (@declaration_wf VLZero I)) fresh))
    as [F add].
  destruct (safe_step (VEnvDeclsWF_to_VEnvWF hist) inj add) as [step safe].
  pose proof (VEnvDeclsWF_decl step hist) as next.
  destruct (restrict_block ord add) as [Q [e sub]].
  rewrite added in e. injection e as <-.
  exists F. split; [reflexivity|]. split; [exact actual|]. split; [exact add|].
  pose proof (proj1 (extend_names names add)) as preserved.
  split; [exact next|]. split; [exact (sound_injective (VEnvDeclsWF_to_VEnvWF next) safe)|].
  split; [exact preserved|].
  split.
  - refine (@theory_context E F _ _ _ wf_context). intros W H i j T h.
    exact (VEnvOrdered_preserve_VIsDefEq sub h).
  - intro side. split; [exact (VEnvOrdered_preserve_VIsDefEq sub (open_iota side))|].
    intro k. exact (conj (branch_run prior side side (3+k))
      (conj (proj1 (infer_run prior side (2+k)))
        (conj (proj2 (infer_run prior side (1+k))) (checked_run prior side (3+k))))).
Qed.

Print Assumptions available_iff.
Print Assumptions checked_family.
Print Assumptions checked_ctor.
Print Assumptions generated.
Print Assumptions recursors_forced.
Print Assumptions proposals_free.
Print Assumptions replay.
Print Assumptions transport.
Print Assumptions one_recursor.
Print Assumptions safe_step.
Print Assumptions extend_names.
Print Assumptions bridge.
