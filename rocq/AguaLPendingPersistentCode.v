(** The persistent arena records, slot arrays and level metadata columns
    cannot be changed by a worker running with scratch enabled. The
    literal scratch test in intern_* prevents reaching the tier-zero
    push. Each tier-one push keeps its tier argument in local zero. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLArenaMemory
  AguaLArenaSchema AguaLArenaSchemas AguaLFrontIdGet AguaLPendingPool AguaCheckerSourceProgram.
Import ListNotations X64Words X64CompilerBin AguaL AguaLArenaMemory
  AguaLArenaSchema AguaLArenaSchemas AguaLFrontIdGet.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingPersistentCode.

Definition active name := AguaLPendingPool.allowed name &&
  negb (existsb (String.eqb name)
    ["check_pending";"check_pending_go";"check_pending_next";"ct_clear";"cv_clear";
     "de_clear";"flush_caches";"in_clear";"io_clear";"lf_clear";"lq_clear";"lsq_clear";
     "rr_clear";"scratch_drop";"scratch_enter";"scratch_reset";"wc_clear";"wh_clear";"wk_clear"]).
Definition push name := existsb (String.eqb name)
  ["app_push";"bvar_push";"const_push";"forall_push";"fvar_push";"imax_push";"lam_push";
   "letE_push";"lit_push";"ls_push";"max_push";"param_push";"proj_push";"sort_push";
   "succ_push";"zero_push"].
Definition watched a :=
  ((2 <=? a)%nat && (a <=? 40)%nat && negb (Nat.eqb a 24)) ||
  ((55 <=? a)%nat && (a <=? 57)%nat).
Definition protected i :=
  X64Words.eqb i (W 1) || X64Words.eqb i (W 62) ||
  existsb (fun c => X64Words.eqb i (countAddress (constructorSchema c))) allConstructors.
Definition opened m := readWord m (tier0 1) (W 1) = W 1.
Definition Locked fixed s := opened (heap s) /\ (fixed = true -> locals s 0 = W 1).

Definition index_ok fixed i :=
  match i with
  | Const w => negb (protected w)
  | Binary BAdd (Const base) (Binary BAnd (Var O) (Const mask)) =>
      fixed && X64Words.eqb mask (W 1) && negb (protected (add base (W 1)))
  | _ => false
  end.
Definition tier_ok fixed a u :=
  negb (Nat.eqb a 1) &&
  (negb (watched a) || (fixed && match u with Var O => true | _ => false end)).
Definition first_one args :=
  match args with Const x :: _ => X64Words.eqb x (W 1) | _ => false end.
Definition guard b :=
  match b with
  | Compare Ne (Ld64 1 (Const i)) (Const z) =>
      X64Words.eqb i (W 1) && X64Words.eqb z (W 0)
  | _ => false
  end.
Fixpoint returns c :=
  match c with
  | Return _ => true
  | Seq _ d => returns d
  | _ => false
  end.
Definition exits c :=
  match c with Ite b leftBranch _ => guard b && returns leftBranch | _ => false end.

Fixpoint safe fixed c :=
  match c with
  | Skip | Break | Return _ | Stop _ => true
  | Assign x _ => negb fixed || negb (Nat.eqb x 0)
  | St64 a i _ => if Nat.eqb a 1 then index_ok fixed i else negb (watched a)
  | St64T a u _ _ | St32T a u _ _ => tier_ok fixed a u
  | Seq a b => safe fixed a && (exits a || safe fixed b)
  | Ite _ a b => safe fixed a && safe fixed b
  | While _ a => safe fixed a
  | Call _ f args => negb fixed && active f && (negb (push f) || first_one args)
  | _ => false
  end.
Definition check (p : program) :=
  forallb (fun entry => negb (active (fst entry)) ||
    safe (push (fst entry)) (body (snd entry))) p.
Lemma checked : check AguaCheckerSourceProgram = true.
Proof. vm_compute. reflexivity. Qed.
Lemma closed p : check p = true ->
  forall name fd, active name = true -> lookup p name = Some fd -> safe (push name) (body fd) = true.
Proof.
  induction p as [|[key decl] rest IH]; intros Program name fd Allowed Find; [discriminate|].
  cbn [check forallb fst snd] in Program. apply andb_true_iff in Program as [Head Tail].
  cbn [lookup] in Find. destruct (String.eqb name key) eqn:Same.
  - apply String.eqb_eq in Same. subst name. injection Find as Eq. subst fd.
    rewrite Allowed in Head. exact Head.
  - exact (IH Tail _ _ Allowed Find).
Qed.

Lemma index_safe fixed i s j :
  Locked fixed s -> index_ok fixed i = true -> evalE i s = Ok j -> protected j = false.
Proof.
  intros [_ Tier] Safe Run.
  destruct i as [w|x|op l r|a y|a y|a|a|cmp l r|data y|g|a t y|a t|source y|a t y|a t y high];
    cbn [index_ok] in Safe; try discriminate Safe.
  - cbn [evalE] in Run. injection Run as Same. subst j. apply negb_true_iff in Safe. exact Safe.
  - destruct op; try discriminate Safe. destruct l; try discriminate Safe.
    destruct r; try discriminate Safe. destruct b; try discriminate Safe.
    destruct r1 as [u|x|op y z|a y|a y|a|a|cmp y z|data y|g|a t y|a t|source y|a t y|a t y high];
      try discriminate Safe.
    destruct x; try discriminate Safe.
    destruct r2; try discriminate Safe.
    apply andb_true_iff in Safe as [Mode Keep]. apply andb_true_iff in Mode as [Fixed Mask].
    apply X64Words.eqb_spec in Mask. subst w0.
    cbn [evalE bind] in Run. rewrite (Tier Fixed) in Run. injection Run as Same. subst j.
    apply negb_true_iff in Keep. exact Keep.
Qed.

Lemma guard_true b s value :
  opened (heap s) -> guard b = true -> evalC b s = Ok value -> value = true.
Proof.
  intros Flag Test Eval. destruct b as [op l r|l r|l r|l]; try discriminate Test.
  destruct op; try discriminate Test.
  destruct l as [w|x|op y z|a y|a y|a|a|cmp y z|data y|g|a t y|a t|source y|a t y|a t y high];
    try discriminate Test.
  destruct a as [|[|a]]; try discriminate Test. destruct y; try discriminate Test.
  destruct r; try discriminate Test.
  cbn [guard] in Test. apply andb_true_iff in Test as [Index Zero].
  apply X64Words.eqb_spec in Index. apply X64Words.eqb_spec in Zero. subst w w0.
  cbn [evalC evalE bind] in Eval.
  destruct (ld64 (heap s) (tier0 1) (W 1)) as [v|e] eqn:Cell; cbn [bind] in Eval; [|discriminate].
  pose proof (front_id_ld64 _ _ _ _ Cell) as Read. unfold opened in Flag. rewrite Flag in Read.
  subst v. injection Eval as Same. symmetry. exact Same.
Qed.

Lemma returns_no_normal p k c s t : returns c = true -> step p k c s = Ok (Normal,t) -> False.
Proof.
  revert s. induction c as [|x e|a i e|a i e|c1 IHc1 c2 IHc2|b c IHc d IHd|b c IHc|
    |es|xs f args|e|g e|a tier i e|dest di source si n|dest di source si n|x source i e classes|a tier i e];
    intros s Test Run; cbn [returns] in Test; try discriminate Test.
  - cbn [step] in Run. destruct (step p k c1 s) as [[r mid]|e]; [|discriminate].
    destruct r; cbn [bind] in Run; try discriminate Run.
    exact (IHc2 mid Test Run).
  - cbn [step] in Run. destruct (evalArgs es s); discriminate.
Qed.

Lemma exits_no_normal p k c s t :
  opened (heap s) -> exits c = true -> step p k c s = Ok (Normal,t) -> False.
Proof.
  intros Flag Test Run. destruct c as [|x e|a i e|a i e|c d|b c d|b c| |es|xs f args|e|g e|
    a tier i e|dest di source si n|dest di source si n|x source i e classes|a tier i e];
    cbn [exits] in Test; try discriminate Test.
  apply andb_true_iff in Test as [Guard Returns].
  cbn [step] in Run. destruct (evalC b s) as [v|e] eqn:Eval; cbn [bind] in Run; [|discriminate].
  rewrite (guard_true b s v Flag Guard Eval) in Run. exact (returns_no_normal p k _ _ _ Returns Run).
Qed.

End AguaLPendingPersistentCode.
Print Assumptions AguaLPendingPersistentCode.checked AguaLPendingPersistentCode.closed
  AguaLPendingPersistentCode.index_safe AguaLPendingPersistentCode.exits_no_normal.
