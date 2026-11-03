(** Erasing the installed equality proof type from characteristic clauses.
    Every value equality follows from the checked Eq model and actual guards. *)
From Stdlib Require Import Lists.List Bool.Bool micromega.Lia.
From ConLeche Require Import SetTheory Syntax SyntaxEquality Denotes Semantics Kernel BasisSyntax CoreNative CoreLiterals
  LiteralSound OpenTyping NatOperationChecks NatEquationContext NatWfChecks NatWfTyping NatWfStatements
  NatWfEquality NatWfAccepted.
Import ListNotations.
Unset Implicit Arguments.
Module NatWfValueClauses.
Import CoreNative CoreLiterals OpenTyping NatOperationChecks NatEquationContext NatWfChecks NatWfTyping.
Definition Equation {V : Type} `{ST : SetTheory V} (env : Env) (cv : Name->(Name->nat)->V) phi rho e :=
  match e with
  | EApp (EApp (EApp _ _) a) b=>interp cv env phi rho (readAt 2 a)=interp cv env phi rho (readAt 2 b)
  | _=>False end.
Section Clauses.
Context {V : Type} `{ST : SetTheory V}.
Variable (env : Env) (m : EnvModel env) (phi : Name->nat) (c : Name).
Hypothesis wf_name : Name_mem c natOpWfNames=true.
Hypothesis guard : divModEnvGuard env c=true.
Lemma facts :
  natLitSupported env=true /\ Env_find env eqName=Some BasisSyntax.eqRaw /\
  LiteralSound.MonoDecl env boolName (ESort (LSucc LZero)) /\
  LiteralSound.MonoDecl env boolTrueName (EConst boolName []) /\
  LiteralSound.MonoDecl env boolFalseName (EConst boolName []) /\
  (forall n, Name_mem n (natOpDeps c)=true -> natOpStoredOk env n=true).
Proof.
  pose proof guard as hg; unfold divModEnvGuard in hg.
  apply andb_true_iff in hg as [hg hbf]; apply andb_true_iff in hg as [hg hbt];
    apply andb_true_iff in hg as [hg heq]; apply andb_true_iff in hg as [hguard hp].
  assert (hEq : Env_find env eqName=Some BasisSyntax.eqRaw).
  { destruct (Env_find env eqName) as [ci|] eqn:hfind; [|discriminate]; apply ci_eqb_true in heq; subst ci; reflexivity. }
  assert (hPins : forall n, Name_mem n (natOpDeps c)=true -> natOpStoredOk env n=true).
  { intros n hi; apply forallb_forall with (x:=n) in hp; [exact hp|apply NatWfStatements.name_in; exact hi]. }
  assert (hble : natOpStoredOk env natBleName=true).
  { apply forallb_forall with (x:=natBleName) in hp; [exact hp|apply NatWfStatements.ble_dependency; exact wf_name]. }
  pose proof (NatWfStatements.bool_type env hble) as hBool.
  unfold natOpGuard in hguard; apply andb_true_iff in hguard as [hguard hb]; apply andb_true_iff in hguard as [hn _].
  change (Name_mem c natDivModNames=true) in wf_name; rewrite wf_name,orb_true_r in hb.
  apply andb_true_iff in hb as [htrue hfalse]; apply LiteralSound.mono_guard in htrue,hfalse.
  exact (conj hn (conj hEq (conj hBool (conj htrue (conj hfalse hPins))))).
Qed.
Lemma eq_reading : forall rho fragment t e,
  Sat (em_cval m) env phi gamma rho ->
  Infer env gamma (EConst t []) (ESort (LSucc LZero)) ->
  (forall e, fragment e=true -> Infer env gamma (readAt 2 e) (EConst t [])) ->
  NatWfStatements.eqCheck fragment t e=true ->
  (Equation env (em_cval m) phi rho e <-> exists witness, witness ∈ˢ interp (em_cval m) env phi rho (readAt 2 e)).
Proof.
  intros rho fragment t e hs ht hfrag he; destruct (NatWfStatements.eq_parts fragment t e he) as [a [b [-> [ha hb]]]].
  unfold Equation; change (interp (em_cval m) env phi rho (readAt 2 a)=interp (em_cval m) env phi rho (readAt 2 b) <->
    exists witness, witness ∈ˢ interp (em_cval m) env phi rho (eqExprAt t (readAt 2 a) (readAt 2 b))).
  destruct facts as [_ [hEq _]]; split.
  - intro h; exists pt; exact (NatWfEquality.introduce env m phi hEq gamma rho t _ _ hs ht (hfrag a ha) (hfrag b hb) h).
  - intros [w h]; exact (NatWfEquality.eliminate env m phi hEq gamma rho t _ _ w hs ht (hfrag a ha) (hfrag b hb) h).
Qed.
Theorem statement : forall stmt,
  In stmt (divModCertStmts c) -> NatWfAccepted.Holds env (em_cval m) phi stmt -> forall rho,
  Sat (em_cval m) env phi gamma rho ->
  Forall (Equation env (em_cval m) phi rho) (fst stmt) -> Equation env (em_cval m) phi rho (snd stmt).
Proof.
  intros stmt hin hholds rho hs hhyps.
  destruct facts as [hn [hEq [hBool [htrue [hfalse hPins]]]]].
  destruct (LiteralSound.nat_guard env hn) as [hNat _].
  assert (hslots : NatSlots 2 gamma) by (repeat split; reflexivity).
  assert (hNtype : Infer env gamma (EConst natName []) (ESort (LSucc LZero))) by (apply LiteralSound.infer_mono; [exact hNat|reflexivity]).
  assert (hBtype : Infer env gamma (EConst boolName []) (ESort (LSucc LZero))) by (apply LiteralSound.infer_mono; [exact hBool|reflexivity]).
  pose proof (NatWfStatements.all_statements c wf_name) as hall; apply forallb_forall with (x:=stmt) in hall; [|exact hin].
  unfold NatWfStatements.statementOK in hall; apply andb_true_iff in hall as [hh ht].
  apply (proj2 (eq_reading rho (natFrag (natOpDeps c)) natName (snd stmt) hs hNtype
    (nat_typed (natOpDeps c) env 2 gamma hn hslots hPins) ht)).
  apply hholds; [exact hs|].
  apply Forall_forall; intros hyp hi.
  apply forallb_forall with (x:=hyp) in hh; [|exact hi].
  apply (proj1 (eq_reading rho (boolFrag (natOpDeps c)) boolName hyp hs hBtype
    (bool_typed (natOpDeps c) env 2 gamma hn hslots hPins htrue hfalse) hh)).
  apply Forall_forall with (x:=hyp) in hhyps; assumption.
Qed.
End Clauses.
End NatWfValueClauses.
Print Assumptions NatWfValueClauses.statement.
