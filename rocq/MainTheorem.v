(** * MainTheorem.v: Environment Model Preservation, `model_exists`, and `no_False_declaration`
    Ported from:
    - whitepaper/Fragment/Decl.lean
    - whitepaper/Fragment/Consistency.lean
    - ConLeche/Model/Fold.lean
    - ConLeche/Model/Capstone.lean
    - ConLeche/MainTheorem.lean
    - ConLeche/Challenge.lean
*)

From Stdlib Require Import Arith.PeanoNat.
From Stdlib Require Import Bool.Bool.
From Stdlib Require Import Lists.List.
From Stdlib Require Import micromega.Lia.
From ConLeche Require Import SetTheory.
From ConLeche Require Import Syntax.
From ConLeche Require Import Denotes.
From ConLeche Require Import Semantics.
From ConLeche Require Import Kernel.
From ConLeche Require Import Frontend.
From ConLeche Require Import CoreBridge Omega NatModel.

From ConLeche Require Import EnvExtend NatInstall QuotInstall EqInstall ZeroInstall SyntaxEquality.

From ConLeche Require Import EnvironmentGrowth GrowingModels.
Import ListNotations EnvironmentGrowth.

Section CoreMainTheorems.
Context {V : Type} (C : P.Ops V) (M : P.Meta V) (H : P.Laws C).
Let ST : SetTheory V := fromCore C M H.
Local Existing Instance ST.

(** ** 3. Single-Step and Multi-Step Declaration Model Preservation *)

Theorem checkDecl_growing : forall (fuel : nat) (mode : CheckMode)
    (env env' : Env) (d : Declaration) (m : EnvModel env),
  checkDecl fuel mode env d = inr env' ->
  GrowingModel m env'.
Proof.
  intros fuel mode env env' d m Hchk.
  unfold checkDecl in Hchk.
  destruct (negb (verifiedChecks mode)); [discriminate |].
  destruct d as [cv | cv val hint | cv val | cv val | [| | | |] | block nP | qk cv];
    try discriminate.
  - (* DeclDefn *)
    destruct (isReservedBasisName (cv_name cv)) eqn:Hres; [discriminate |].
    destruct (Env_find env (cv_name cv)) eqn:Hfresh; [discriminate |].
    destruct (checkClosedTypeAndVal fuel env (cv_type cv) val) eqn:Hok; [| discriminate].
    inversion Hchk; subst env'.
    eapply (@GrowingModels.checked_growing V ST fuel env m (CIDefn cv val hint) val Hres Hfresh Hok).
    intros v Hv. simpl in Hv. inversion Hv. reflexivity.
  - (* DeclThm *)
    destruct (isReservedBasisName (cv_name cv)) eqn:Hres; [discriminate |].
    destruct (Env_find env (cv_name cv)) eqn:Hfresh; [discriminate |].
    destruct (checkClosedTypeAndVal fuel env (cv_type cv) val) eqn:Hok; [| discriminate].
    inversion Hchk; subst env'.
    eapply (@GrowingModels.checked_growing V ST fuel env m (CIThm cv) val Hres Hfresh Hok).
    intros v Hv. discriminate.
  - (* DeclOpaque *)
    destruct (isReservedBasisName (cv_name cv)) eqn:Hres; [discriminate |].
    destruct (Env_find env (cv_name cv)) eqn:Hfresh; [discriminate |].
    destruct (checkClosedTypeAndVal fuel env (cv_type cv) val) eqn:Hok; [| discriminate].
    inversion Hchk; subst env'.
    eapply (@GrowingModels.checked_growing V ST fuel env m (CIAxiom cv) val Hres Hfresh Hok).
    intros v Hv. discriminate.
  - (* BasisEq *)
    destruct (Env_find env eqName) eqn:Hfresh; [discriminate |].
    destruct (Env_find env eqReflName) eqn:Hrefl; [discriminate |].
    destruct (Env_find env eqRecName) eqn:Hrec; [discriminate |].
    inversion Hchk; subst env'.
    exact (@GrowingModels.eq_growing V C M H env m Hfresh Hrefl Hrec).
  - (* BasisNat *)
    destruct (Env_find env natName) eqn:Hfresh; [discriminate |].
    destruct (Env_find env natZeroName) eqn:HfreshZero; [discriminate |].
    destruct (Env_find env natSuccName) eqn:HfreshSucc; [discriminate |].
    destruct (Env_find env natRecName) eqn:HfreshRec; [discriminate |].
    inversion Hchk; subst env'.
    exact (@GrowingModels.nat_growing V C M H env m Hfresh HfreshZero HfreshSucc HfreshRec).
  - (* BasisEmpty *)
    destruct (Env_find env emptyName) eqn:Hfresh; [discriminate |].
    destruct (Env_find env emptyRecName) eqn:Hrec; [discriminate |].
    inversion Hchk; subst env'.
    exact (@GrowingModels.empty_growing V C M H env m Hfresh Hrec).
  - (* BasisFalse *)
    destruct (Env_find env falseName) eqn:Hfresh; [discriminate |].
    destruct (Env_find env falseRecName) eqn:Hrec; [discriminate |].
    inversion Hchk; subst env'.
    exact (@GrowingModels.false_growing V C M H env m Hfresh Hrec).
  - (* BasisQuot *)
    destruct (Env_find env eqName) as [eqPin|] eqn:Hpin; [|discriminate].
    destruct (ci_eq_dec eqPin eqCI) as [->|]; [|discriminate].
    destruct (Env_find env quotName) eqn:Hfresh; [discriminate |].
    destruct (Env_find env quotMkName) eqn:Hmk; [discriminate |].
    destruct (Env_find env quotLiftName) eqn:Hlift; [discriminate |].
    destruct (Env_find env quotIndName) eqn:Hind; [discriminate |].
    destruct (Env_find env quotSoundName) eqn:Hsound; [discriminate |].
    inversion Hchk; subst env'.
    exact (@GrowingModels.quot_growing V C M H env m Hpin Hfresh Hmk Hlift Hind Hsound).
  - (* DeclInd *)
    destruct block as [| ci1 [| ci2 [| ci3 [| ci4 rest_b]]]]; try discriminate.
    + (* [CIInd cv caps] *)
      destruct ci1 as [| | | cv caps | |]; try discriminate.
      destruct (isReservedBasisName (cv_name cv)) eqn:Hres; [discriminate |].
      destruct (Env_find env (cv_name cv)) eqn:Hfresh; [discriminate |].
      destruct (checkSortTele defaultFuel env (cv_type cv)) eqn:Hsort; [| discriminate].
      inversion Hchk; subst env'.
      exact (@GrowingModels.sort_growing V ST defaultFuel env m (CIInd cv caps) Hres Hfresh Hsort eq_refl).
    + (* [CIInd cv caps; CIRec rcv majorIdx rulePrefix (rl :: rules)] *)
      destruct ci1 as [| | | cv caps | |]; try discriminate.
      destruct ci2 as [| | | | | rcv majorIdx rulePrefix [| rl rules]]; try discriminate.
      destruct (isReservedBasisName (cv_name cv)) eqn:Hres1; [discriminate |].
      destruct (Env_find env (cv_name cv)) eqn:Hfresh1; [discriminate |].
      destruct (checkSortTele defaultFuel env (cv_type cv)) eqn:Hsort1; [| discriminate].
      set (env1 := mkEnv (CIInd cv caps :: env_consts env) (env_tables env)) in *.
      destruct (isReservedBasisName (cv_name rcv)) eqn:Hres2; [discriminate |].
      destruct (Env_find env1 (cv_name rcv)) eqn:Hfresh2; [discriminate |].
      destruct (checkClosedTypeAndVal fuel env1 (cv_type rcv) (rr_rhs rl)) eqn:Hok2;
        [| discriminate].
      inversion Hchk; subst env'.
      pose (m1 := extend_EnvModel_sortTele defaultFuel env m (CIInd cv caps) Hres1 Hfresh1 Hsort1 eq_refl).
      eapply (@growing_chain V ST env m env1 m1 _); [apply GrowingModels.sort_growth|].
      eapply (@GrowingModels.checked_growing V ST fuel env1 m1
                (CIRec rcv majorIdx rulePrefix (rl :: rules)) (rr_rhs rl)
                Hres2 Hfresh2 Hok2).
      intros v Hv. discriminate.
    + (* [CIInd cv caps; CICtor ccv numParams numFields; CIRec rcv majorIdx rulePrefix (rl :: rules)] *)
      destruct ci1 as [| | | cv caps | |]; try discriminate.
      destruct ci2 as [| | | | ccv numParams numFields | ? ? ? [| ? ?]]; try discriminate.
      destruct ci3 as [| | | | | rcv majorIdx rulePrefix [| rl rules]]; try discriminate.
      destruct (isReservedBasisName (cv_name cv)) eqn:Hres1; [discriminate |].
      destruct (Env_find env (cv_name cv)) eqn:Hfresh1; [discriminate |].
      destruct (checkSortTele defaultFuel env (cv_type cv)) eqn:Hsort1; [| discriminate].
      set (env1 := mkEnv (CIInd cv caps :: env_consts env) (env_tables env)) in *.
      destruct (isReservedBasisName (cv_name ccv)) eqn:Hres2; [discriminate |].
      destruct (Env_find env1 (cv_name ccv)) eqn:Hfresh2; [discriminate |].
      destruct (checkSortTele defaultFuel env1 (cv_type ccv)) eqn:Hsort2; [| discriminate].
      set (env2 := mkEnv (CICtor ccv numParams numFields :: env_consts env1) (env_tables env1)) in *.
      destruct (isReservedBasisName (cv_name rcv)) eqn:Hres3; [discriminate |].
      destruct (Env_find env2 (cv_name rcv)) eqn:Hfresh3; [discriminate |].
      destruct (checkClosedTypeAndVal fuel env2 (cv_type rcv) (rr_rhs rl)) eqn:Hok3;
        [| discriminate].
      inversion Hchk; subst env'.
      pose (m1 := extend_EnvModel_sortTele defaultFuel env m (CIInd cv caps) Hres1 Hfresh1 Hsort1 eq_refl).
      pose (m2 := extend_EnvModel_sortTele defaultFuel env1 m1 (CICtor ccv numParams numFields) Hres2 Hfresh2 Hsort2 eq_refl).
      eapply (@growing_chain V ST env m env1 m1 _); [apply GrowingModels.sort_growth|].
      eapply (@growing_chain V ST env1 m1 env2 m2 _); [apply GrowingModels.sort_growth|].
      eapply (@GrowingModels.checked_growing V ST fuel env2 m2
                (CIRec rcv majorIdx rulePrefix (rl :: rules)) (rr_rhs rl)
                Hres3 Hfresh3 Hok3).
      intros v Hv. discriminate.
    + destruct ci1; try discriminate;
      destruct ci2 as [| | | | | ? ? ? [| ? ?]]; try discriminate;
      destruct ci3 as [| | | | | ? ? ? [| ? ?]]; discriminate.
  - (* DeclQuot *)
    destruct qk; try discriminate;
      (destruct (isReservedBasisName (cv_name cv)) eqn:Hres; [discriminate |];
       destruct (Env_find env (cv_name cv)) eqn:Hfresh; [discriminate |];
       destruct (checkSortTele defaultFuel env (cv_type cv)) eqn:Hsort; [| discriminate];
       inversion Hchk; subst env';
       exact (@GrowingModels.sort_growing V ST defaultFuel env m (CIAxiom cv) Hres Hfresh Hsort eq_refl)).
Defined.

Definition checkDecl_preserves (fuel : nat) (mode : CheckMode)
    (env env' : Env) (d : Declaration) (m : EnvModel env)
    (h : checkDecl fuel mode env d = inr env') : EnvModel env' :=
  projT1 (checkDecl_growing fuel mode env env' d m h).
Theorem checkDecl_preserves_growth : forall fuel mode env env' d m h,
  Grows env (em_cval m) env' (em_cval (checkDecl_preserves fuel mode env env' d m h)).
Proof. intros; exact (projT2 (checkDecl_growing fuel mode env env' d m h)). Qed.

Theorem checkDeclsPure_go_growing : forall (fuel : nat) (mode : CheckMode)
    (ds : list Declaration) (env envFinal : Env) (m : EnvModel env),
  checkDeclsPure_go fuel mode env ds = inr envFinal ->
  GrowingModel m envFinal.
Proof.
  intros fuel mode ds.
  induction ds as [|d rest IH]; intros env envFinal m Hgo; simpl in Hgo.
  - inversion Hgo; subst; apply growing_refl.
  - destruct (checkDecl fuel mode env d) as [err|env'] eqn:Hstep; [discriminate|].
    destruct (checkDecl_growing fuel mode env env' d m Hstep) as [m' hg].
    destruct (IH env' envFinal m' Hgo) as [mf hrest].
    exists mf; exact (grows_trans hg hrest).
Defined.
Definition checkDeclsPure_go_preserves (fuel : nat) (mode : CheckMode)
    (ds : list Declaration) (env envFinal : Env) (m : EnvModel env)
    (h : checkDeclsPure_go fuel mode env ds = inr envFinal) : EnvModel envFinal :=
  projT1 (checkDeclsPure_go_growing fuel mode ds env envFinal m h).
Theorem checkDeclsPure_go_preserves_growth : forall fuel mode ds env envFinal m h,
  Grows env (em_cval m) envFinal
    (em_cval (checkDeclsPure_go_preserves fuel mode ds env envFinal m h)).
Proof. intros; exact (projT2 (checkDeclsPure_go_growing fuel mode ds env envFinal m h)). Qed.

Theorem checkDeclsPure_sound : forall (mode : CheckMode) (pins : NatOpPinSet)
    (ds : list Declaration) (env : Env),
  checkDeclsPure mode pins ds = inr env ->
  EnvModel env.
Proof.
  intros mode pins ds env Hchk.
  unfold checkDeclsPure in Hchk.
  destruct (isSortExpr (pin_div pins) && isSortExpr (pin_mod pins)); [| discriminate].
  exact (checkDeclsPure_go_preserves defaultFuel mode ds Env_empty env EnvModel_empty Hchk).
Defined.

Theorem checkDecls_sound : forall (mode : CheckMode) (pins : NatOpPinSet)
    (ds : list Declaration) (env : Env),
  checkDecls mode pins ds = inr env ->
  EnvModel env.
Proof.
  intros mode pins ds env Hchk.
  apply checkDecls_implies_checkDeclsPure in Hchk.
  exact (checkDeclsPure_sound mode pins ds env Hchk).
Defined.

(** ** 4. Main Result 1: `model_exists` (ConLeche/MainTheorem.lean:L49 & Challenge.lean:L199)
    Every environment accepted by `checkDecls ModeVerified` has a set-theoretic `Model`. *)

Theorem model_exists : forall (pins : NatOpPinSet) (ds : list Declaration) (env : Env),
  checkDecls ModeVerified pins ds = inr env ->
  inhabited (Model env).
Proof.
  intros pins ds env Hchk.
  constructor.
  apply Model_of_EnvModel.
  exact (checkDecls_sound ModeVerified pins ds env Hchk).
Qed.

(** ** 5. Consistency Corollaries (`no_constant_of_False`, `no_False_theorem_accepted`) *)

Theorem no_constant_of_False : forall (env : Env) (m : Model env) (c : ConstantInfo),
  In c (env_consts env) ->
  cv_type (toConstantVal c) = EConst falseName [] ->
  False.
Proof.
  intros env m c HIn Hty.
  destruct (@model_mem _ _ env m c HIn (fun _ => 0) (fun _ => empty)) as [T [HD Hmem]].
  rewrite Hty in HD.
  pose proof (@model_false_empty _ _ env m (fun _ => 0) (fun _ => empty) T HD) as Heq.
  subst T.
  exact (not_mem_empty Hmem).
Qed.

Theorem no_constant_of_Empty : forall (env : Env) (m : EnvModel env) (c : ConstantInfo),
  In c (env_consts env) ->
  cv_type (toConstantVal c) = EConst emptyName [] ->
  False.
Proof.
  intros env m c HIn Hty.
  destruct (@em_mem _ _ env m c HIn (fun _ => 0) (fun _ => empty)) as [Hw Hmem].
  rewrite Hty in Hw, Hmem.
  simpl in Hw, Hmem.
  destruct Hw as [ci [Hfind _]].
  rewrite Hfind in Hmem.
  rewrite (@em_empty_empty _ _ env m ci _ Hfind) in Hmem.
  exact (not_mem_empty Hmem).
Qed.

Theorem no_proof_of_False_pure : forall (pins : NatOpPinSet) (ds : list Declaration)
    (env : Env) (c : ConstantInfo),
  checkDeclsPure ModeVerified pins ds = inr env ->
  In c (env_consts env) ->
  cv_type (toConstantVal c) = EConst falseName [] ->
  False.
Proof.
  intros pins ds env c Hchk HIn Hty.
  pose proof (Model_of_EnvModel (checkDeclsPure_sound ModeVerified pins ds env Hchk)) as m.
  exact (no_constant_of_False env m c HIn Hty).
Qed.

Theorem no_proof_of_Empty_pure : forall (pins : NatOpPinSet) (ds : list Declaration)
    (env : Env) (c : ConstantInfo),
  checkDeclsPure ModeVerified pins ds = inr env ->
  In c (env_consts env) ->
  cv_type (toConstantVal c) = EConst emptyName [] ->
  False.
Proof.
  intros pins ds env c Hchk HIn Hty.
  pose proof (checkDeclsPure_sound ModeVerified pins ds env Hchk) as m.
  exact (no_constant_of_Empty env m c HIn Hty).
Qed.

Theorem no_proof_of_False_cached : forall (pins : NatOpPinSet) (ds : list Declaration)
    (env : Env) (c : ConstantInfo),
  checkDecls ModeVerified pins ds = inr env ->
  In c (env_consts env) ->
  cv_type (toConstantVal c) = EConst falseName [] ->
  False.
Proof.
  intros pins ds env c Hchk HIn Hty.
  pose proof (Model_of_EnvModel (checkDecls_sound ModeVerified pins ds env Hchk)) as m.
  exact (no_constant_of_False env m c HIn Hty).
Qed.

Theorem no_proof_of_Empty_cached : forall (pins : NatOpPinSet) (ds : list Declaration)
    (env : Env) (c : ConstantInfo),
  checkDecls ModeVerified pins ds = inr env ->
  In c (env_consts env) ->
  cv_type (toConstantVal c) = EConst emptyName [] ->
  False.
Proof.
  intros pins ds env c Hchk HIn Hty.
  pose proof (checkDecls_sound ModeVerified pins ds env Hchk) as m.
  exact (no_constant_of_Empty env m c HIn Hty).
Qed.

Theorem no_False_theorem_accepted : forall (pins : NatOpPinSet) (ds : list Declaration)
    (env : Env) (n : Name) (ls : list Name) (v : Expr),
  In (DeclThm (mkConstantVal n ls (EConst falseName [])) v) ds ->
  checkDecls ModeVerified pins ds <> inr env.
Proof.
  intros pins ds env n ls v HIn Hchk.
  pose proof (checkDecls_thmDecl_const ModeVerified pins ds env
                (mkConstantVal n ls (EConst falseName [])) v Hchk HIn) as Hci.
  exact (no_proof_of_False_cached pins ds env
           (CIThm (mkConstantVal n ls (EConst falseName []))) Hchk Hci eq_refl).
Qed.

(** ** 6. Main Result 2: `no_False_declaration` (ConLeche/MainTheorem.lean:L113 & Challenge.lean:L221)
    The end-to-end pipeline (`builtinPreludeE >>= parseChunks >>= preparePrelude >>= checkDecls`)
    rejects any chunk stream matching the 4-line `lean4export` JSON template `jsonWithTheoremFalse`. *)

Definition runPipeline (chunks : list ByteArray) : KernelError + Env :=
  match builtinPreludeE with
  | inl e => inl e
  | inr (prelude, pins) =>
    match parseChunks chunks with
    | inl e => inl e
    | inr ds =>
      match preparePrelude prelude ds with
      | inl e => inl e
      | inr all => checkDecls ModeVerified pins all
      end
    end
  end.

Theorem no_False_declaration : forall (chunks : list ByteArray),
  jsonWithTheoremFalse chunks ->
  exists e : KernelError, runPipeline chunks = inl e.
Proof.
  intros chunks Hfalse.
  unfold runPipeline, builtinPreludeE.
  destruct (parseChunks chunks) as [e | ds] eqn:Hparse.
  - exists e. reflexivity.
  - destruct (preparePrelude builtinPreludeDecls ds) as [e | all] eqn:Hprep.
    + exists e. reflexivity.
    + destruct (checkDecls ModeVerified (mkNatOpPinSet 0 (ESort LZero) (ESort LZero)) all)
        as [e | env] eqn:Hchk.
      * exists e. reflexivity.
      * exfalso.
        destruct (parseChunks_jsonWithTheoremFalse chunks ds Hfalse Hparse) as [n [v HIn_ds]].
        pose proof (mem_preparePrelude builtinPreludeDecls ds all
                      (DeclThm (mkConstantVal n [] (EConst falseName [])) v)
                      Hprep (or_intror HIn_ds)) as HIn_all.
        exact (no_False_theorem_accepted
                 (mkNatOpPinSet 0 (ESort LZero) (ESort LZero))
                 all env n [] v HIn_all Hchk).
Qed.

End CoreMainTheorems.

(** Verification that all main theorems are completely axiom-free
    ("Closed under the global context"): *)
Print Assumptions lfpFamSet_eq.
Print Assumptions lfpFamSet_induction.
Print Assumptions Denotes_functional.
Print Assumptions kernel_sound.
Print Assumptions parseChunks_jsonWithTheoremFalse.
Print Assumptions model_exists.
Print Assumptions no_False_theorem_accepted.
Print Assumptions no_False_declaration.
