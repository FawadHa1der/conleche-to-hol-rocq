(** Constructor-directed iota firing from Kernel/Core.lean and CoreDefs.lean.
    [iotaRec] factors out the source's major-preparation operation. The K/eta/
    literal preparation implementation and the recursive core knot are separate
    obligations; a caller cannot substitute arbitrary preparation in a soundness
    theorem. The firing body retains the exact three-way runtime decision. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From ConLeche Require Import Syntax LevelCompare BlockInstall BasisSyntax.
Import ListNotations.
Unset Implicit Arguments.
Module IotaExecution.
Import BlockInstallation.
Fixpoint peelPis n e := match n,e with
  | 0,_ => Some e | S n,EForall _ b => peelPis n b | _,_ => None end.
Fixpoint piResult e := match e with EForall _ b => piResult b | _ => e end.
Fixpoint piResidual e args := match args,e with
  | [],_ => Some e | a::args,EForall _ b => piResidual (instantiate1 b a 0) args
  | _,_ => None end.
Fixpoint instSpine args t e := match args with
  | [] => e | a::args => instSpine args (t-1) (instantiate1 e a t) end.
Definition capsNeverZero lps us caps :=
  UniverseCompare.isNever (UniverseCompare.substPW lps us
    (match caps_sortZ caps with None => UniverseCompare.Never
      | Some ps => UniverseCompare.IfAllZero ps end)).
Definition iotaCtorNeverProp env cvj us :=
  match getAppFn (piResult (cv_type cvj)) with
  | EConst T _ => match Env_find env T with
    | Some (CIInd cvT caps) => (length (cv_lparams cvT) =? length us) &&
        capsNeverZero (cv_lparams cvT) us caps
    | _ => false end
  | _ => false end.
Definition iotaCase3 env rl cvj us := negb (rr_k rl) && negb (iotaCtorNeverProp env cvj us).
Definition recRuleK rules := match rules with [rl] => rr_k rl | _ => false end.
Definition recFireComparands rl lps us cvjLps args rP :=
  match rr_fire rl with
  | FireNested lvls pins =>
    (map (UniverseCompare.subst lps us) lvls,
     map (fun p => instSpine (firstn rP args) (rP-1) (instantiateLevels lps us p)) pins)
  | FirePlain =>
    (map (fun p => UniverseCompare.subst lps us (LParam p)) cvjLps,
     firstn (rr_ctorParams rl) args) end.
Fixpoint iotaCertsFull ops env depth ty args : Result bool :=
  match args,ty with
  | [],_ => ret true
  | arg::rest,EForall A B =>
    ta <- opInfer ops env depth arg ;;
    ok <- opDefEq ops env depth ta A ;;
    if ok then iotaCertsFull ops env depth (instantiate1 B arg 0) rest else ret false
  | _,_ => ret false end.
Fixpoint defEqList ops env depth xs ys : Result bool :=
  match xs,ys with
  | [],[] => ret true
  | x::xs,y::ys => ok <- opDefEq ops env depth x y ;;
    if ok then defEqList ops env depth xs ys else ret false
  | _,_ => ret false end.
Definition iotaIndexOk ops env depth mI rP cnP tyCtor margs idx : Result bool :=
  if mI =? rP then ret true else
  match piResidual tyCtor margs with
  | Some residual => defEqList ops env depth (skipn cnP (getAppArgs residual)) idx
  | None => ret false end.
Definition fireCheck mode ops env depth cv mI rP rl cvj us usj args margs : Result bool :=
  let cmp := recFireComparands rl (cv_lparams cv) us (cv_lparams cvj) args rP in
  if verifiedChecks mode && iotaCase3 env rl cvj (fst cmp) then
    levelOk <- liftFueled UniverseMismatch (UniverseCompare.isEquivList usj (fst cmp)) ;;
    if levelOk then
      paramsOk <- defEqList ops env depth (firstn (rr_ctorParams rl) margs) (snd cmp) ;;
      if paramsOk then
        certsOk <- iotaCertsFull ops env depth (instantiateLevels (cv_lparams cvj) usj (cv_type cvj)) margs ;;
        if certsOk then iotaIndexOk ops env depth mI rP (rr_ctorParams rl)
          (instantiateLevels (cv_lparams cvj) usj (cv_type cvj)) margs (skipn rP (firstn mI args))
        else ret false
      else ret false
    else ret false
  else ret true.
Definition iotaPrepared mode ops env depth cv mI rP rules us args major : Result (option Expr) :=
  match getAppFn major with
  | EConst cj usj => match Env_find env cj with
    | Some (CICtor cvj _ _) =>
      match find (fun r => Name_eqb (rr_ctor r) cj) rules with
      | Some rl => let margs := getAppArgs major in
        if length margs =? rr_ctorParams rl + rr_nfields rl then
          ok <- fireCheck mode ops env depth cv mI rP rl cvj us usj args margs ;;
          if ok then ret (Some (mkAppN (instantiateLevels (cv_lparams cv) us (rr_rhs rl))
            (firstn rP args ++ skipn (rr_ctorParams rl) margs))) else ret None
        else ret None
      | None => ret None end
    | _ => ret None end
  | _ => ret None end.
Definition PrepareMajor := Env -> nat -> Name -> list RecRule -> Expr -> Result Expr.
Definition iotaRec mode ops (prepareMajor : PrepareMajor) env depth e : Result (option Expr) :=
  match getAppFn e with
  | EConst c us => match Env_find env c with
    | Some (CIRec cv mI rP rules) => let args := getAppArgs e in
      if (length args =? mI+1) && (length us =? length (cv_lparams cv)) &&
        isSome (peelPis (mI+1) (cv_type cv)) then
        major <- prepareMajor env depth c rules (nth mI args (EBVar 0)) ;;
        iotaPrepared mode ops env depth cv mI rP rules us args major
      else ret None
    | _ => ret None end
  | _ => ret None end.

Lemma fireCheck_unconditional : forall mode ops env depth cv mI rP rl cvj us usj args margs,
  verifiedChecks mode = false \/
  iotaCase3 env rl cvj (fst (recFireComparands rl (cv_lparams cv) us (cv_lparams cvj) args rP)) = false ->
  fireCheck mode ops env depth cv mI rP rl cvj us usj args margs = ret true.
Proof.
  intros; unfold fireCheck; destruct H as [h|h]; rewrite h; [reflexivity|rewrite andb_false_r; reflexivity].
Qed.
Lemma recFireComparands_fst : forall rl lps us cvjLps args rP,
  fst (recFireComparands rl lps us cvjLps args rP) =
  fst (recFireComparands rl lps us cvjLps [] rP).
Proof. intros; unfold recFireComparands; destruct (rr_fire rl); reflexivity. Qed.
Theorem defEqList_success : forall ops env depth xs ys,
  defEqList ops env depth xs ys = ret true ->
  Forall2 (fun a b => opDefEq ops env depth a b = ret true) xs ys.
Proof.
  intros ops env depth xs; induction xs as [|x xs ih]; intros [|y ys] h; try discriminate; [constructor|].
  cbn [defEqList] in h; apply bind_ok in h as [ok [he h]].
  destruct ok; [constructor; [exact he|now apply ih]|discriminate].
Qed.
Inductive CertifiedSpine ops env depth : Expr -> list Expr -> Prop :=
  | cert_nil : forall T, CertifiedSpine ops env depth T []
  | cert_cons : forall A B a args ta,
    opInfer ops env depth a = ret ta -> opDefEq ops env depth ta A = ret true ->
    CertifiedSpine ops env depth (instantiate1 B a 0) args ->
    CertifiedSpine ops env depth (EForall A B) (a::args).
Theorem iotaCertsFull_success : forall ops env depth args ty,
  iotaCertsFull ops env depth ty args = ret true -> CertifiedSpine ops env depth ty args.
Proof.
  intros ops env depth args; induction args as [|a args ih]; intros ty h; [constructor|].
  destruct ty; try discriminate.
  cbn [iotaCertsFull] in h; apply bind_ok in h as [ta [hi h]].
  apply bind_ok in h as [ok [he h]]; destruct ok; [|discriminate].
  econstructor; eauto.
Qed.

Definition identityPreparation : PrepareMajor := fun _ _ _ _ e => ret e.
Theorem nat_zero_run : forall ops env depth l motive z s,
  iotaRec ModeVerified ops identityPreparation (BasisSyntax.natInstalledEnv env) depth
    (mkAppN (EConst natRecName [l]) [motive;z;s;EConst natZeroName []]) =
  ret (Some (mkAppN
    (instantiateLevels [uParamName] [l]
      (rr_rhs (hd (mkRecRule NAnon 0 0 FirePlain (EBVar 0) false false)
        (match BasisSyntax.natRecRaw with CIRec _ _ _ rs => rs | _ => [] end)))) [motive;z;s])).
Proof. intros; reflexivity. Qed.
Theorem nat_succ_run : forall ops env depth l motive z s n,
  iotaRec ModeVerified ops identityPreparation (BasisSyntax.natInstalledEnv env) depth
    (mkAppN (EConst natRecName [l]) [motive;z;s;EApp (EConst natSuccName []) n]) =
  ret (Some (mkAppN
    (instantiateLevels [uParamName] [l]
      (rr_rhs (nth 1 (match BasisSyntax.natRecRaw with CIRec _ _ _ rs => rs | _ => [] end)
        (mkRecRule NAnon 0 0 FirePlain (EBVar 0) false false)))) [motive;z;s;n])).
Proof. intros; reflexivity. Qed.
End IotaExecution.
Print Assumptions IotaExecution.iotaCertsFull_success.
Print Assumptions IotaExecution.nat_zero_run.
Print Assumptions IotaExecution.nat_succ_run.
