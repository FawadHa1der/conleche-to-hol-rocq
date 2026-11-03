(** Exact finite shape of all eight WF operations' hypotheses and result
    equations. Their scalar walks preserve the installed type pins. *)
From Stdlib Require Import Lists.List Bool.Bool.
From ConLeche Require Import Syntax SyntaxEquality Semantics Kernel BasisSyntax CoreLiterals CoreNative
  LiteralSound OpenTyping NatOperationChecks NatWfChecks NatWfTyping.
Import ListNotations.
Unset Implicit Arguments.
Module NatWfStatements.
Import CoreLiterals CoreNative OpenTyping NatOperationChecks NatWfChecks NatWfTyping.
Definition eqCheck (fragment : Expr->bool) t e := match e with
  | EApp (EApp (EApp head (EConst t' [])) a) b=>
      eqExpr head (EConst eqName [LSucc LZero]) && Name_eqb t' t && fragment a && fragment b
  | _=>false end.
Lemma eq_parts : forall fragment t e, eqCheck fragment t e=true -> exists a b,
  e=eqExprAt t a b /\ fragment a=true /\ fragment b=true.
Proof.
  intros fragment t e h.
  destruct e as [i|i ty|u|c us|f b|A b|A B|A v b|lit|sn i e]; try discriminate.
  destruct f as [i|i ty|u|c us|f a|A b'|A B|A v b'|lit|sn i e]; try discriminate.
  destruct f as [i|i ty|u|c us|head T|A b'|A B|A v b'|lit|sn i e]; try discriminate.
  destruct T as [i|i ty|u|c us|f a'|A b'|A B|A v b'|lit|sn i e]; try discriminate.
  destruct us; [|discriminate]; cbn [eqCheck] in h.
  apply andb_true_iff in h as [h hb]; apply andb_true_iff in h as [h ha]; apply andb_true_iff in h as [hh ht].
  apply eqExpr_true in hh; apply Name_eqb_eq in ht; subst head c; exists a,b; auto.
Qed.
Definition statementOK c stmt :=
  forallb (eqCheck (boolFrag (natOpDeps c)) boolName) (fst stmt) &&
  eqCheck (natFrag (natOpDeps c)) natName (snd stmt).
Theorem all_statements : forall c, Name_mem c natOpWfNames=true ->
  forallb (statementOK c) (divModCertStmts c)=true.
Proof.
  intros c hc; unfold natOpWfNames,natDivModNames in hc; cbn [Name_mem] in hc.
  repeat (apply orb_true_iff in hc; destruct hc as [hc|hc]); try discriminate;
    apply Name_eqb_eq in hc; subst c; vm_compute; reflexivity.
Qed.
Lemma ble_dependency : forall c, Name_mem c natOpWfNames=true -> In natBleName (natOpDeps c).
Proof.
  intros c hc; unfold natOpWfNames,natDivModNames in hc; cbn [Name_mem] in hc.
  repeat (apply orb_true_iff in hc; destruct hc as [hc|hc]); try discriminate;
    apply Name_eqb_eq in hc; subst c; vm_compute; intuition.
Qed.
Theorem equation_typed : forall env d g fragment t e,
  Env_find env eqName=Some BasisSyntax.eqRaw ->
  Infer env g (EConst t []) (ESort (LSucc LZero)) ->
  (forall e, fragment e=true -> Infer env g (readAt d e) (EConst t [])) ->
  eqCheck fragment t e=true -> Infer env g (readAt d e) (ESort LZero).
Proof.
  intros env d g fragment t e he ht hf hc; destruct (eq_parts fragment t e hc) as [a [b [-> [ha hb]]]].
  change (Infer env g (eqExprAt t (readAt d a) (readAt d b)) (ESort LZero)).
  apply eq_typed; [exact he|exact ht|apply hf; exact ha|apply hf; exact hb].
Qed.
Lemma bool_type : forall env, natOpStoredOk env natBleName=true ->
  LiteralSound.MonoDecl env boolName (ESort (LSucc LZero)).
Proof.
  intros env h; unfold natOpStoredOk in h; destruct (Env_find env natBleName) as [ci|]; [|discriminate].
  destruct ci as [cv|cv value hint|cv|cv caps|cv np nf|cv major prefix rules]; try discriminate.
  apply andb_true_iff in h as [_ ht].
  change ((match cv_type cv with
    | EForall A (EForall B T)=>eqExpr A (EConst natName []) && eqExpr B (EConst natName []) &&
        (eqExpr T (EConst boolName []) && monoConstType (Env_find env boolName) (ESort (LSucc LZero)))
    | _=>false end)=true) in ht.
  destruct (cv_type cv); try discriminate; destruct e2; try discriminate.
  apply andb_true_iff in ht as [_ ht]; apply andb_true_iff in ht as [_ ht].
  apply LiteralSound.mono_guard; exact ht.
Qed.
Lemma name_in : forall ns n, Name_mem n ns=true -> In n ns.
Proof.
  induction ns as [|a ns ih]; intros n h; [discriminate|].
  cbn [Name_mem] in h; apply orb_true_iff in h as [h|h].
  - apply Name_eqb_eq in h; subst; left; reflexivity.
  - right; apply ih; exact h.
Qed.
Theorem all_typed : forall env d g c,
  Name_mem c natOpWfNames=true -> divModEnvGuard env c=true -> NatSlots d g ->
  Forall (fun stmt=>Forall (fun h=>Infer env g (readAt d h) (ESort LZero)) (fst stmt) /\
    Infer env g (readAt d (snd stmt)) (ESort LZero)) (divModCertStmts c).
Proof.
  intros env d g c hc hg hslots; unfold divModEnvGuard in hg.
  apply andb_true_iff in hg as [hg hbf]; apply andb_true_iff in hg as [hg hbt];
    apply andb_true_iff in hg as [hg heq]; apply andb_true_iff in hg as [hguard hp].
  assert (hEq : Env_find env eqName=Some BasisSyntax.eqRaw).
  { destruct (Env_find env eqName) as [ci|] eqn:hfind; [|discriminate].
    apply ci_eqb_true in heq; subst ci; reflexivity. }
  assert (hPins : forall n, Name_mem n (natOpDeps c)=true -> natOpStoredOk env n=true).
  { intros n hi; apply forallb_forall with (x:=n) in hp; [exact hp|apply name_in; exact hi]. }
  assert (hble : natOpStoredOk env natBleName=true).
  { apply forallb_forall with (x:=natBleName) in hp; [exact hp|apply ble_dependency; exact hc]. }
  pose proof (bool_type env hble) as hBool.
  unfold natOpGuard in hguard; apply andb_true_iff in hguard as [hguard hb]; apply andb_true_iff in hguard as [hn _].
  change (Name_mem c natDivModNames=true) in hc; rewrite hc,orb_true_r in hb.
  apply andb_true_iff in hb as [htrue hfalse]; apply LiteralSound.mono_guard in htrue,hfalse.
  destruct (LiteralSound.nat_guard env hn) as [hNat _].
  assert (hNtype : Infer env g (EConst natName []) (ESort (LSucc LZero))) by (apply LiteralSound.infer_mono; [exact hNat|reflexivity]).
  assert (hBtype : Infer env g (EConst boolName []) (ESort (LSucc LZero))) by (apply LiteralSound.infer_mono; [exact hBool|reflexivity]).
  pose proof (all_statements c hc) as hall; apply Forall_forall; intros stmt hi.
  apply forallb_forall with (x:=stmt) in hall; [|exact hi]; unfold statementOK in hall; apply andb_true_iff in hall as [hhyps he].
  split.
  - apply Forall_forall; intros hyp hh; apply forallb_forall with (x:=hyp) in hhyps; [|exact hh].
    apply equation_typed with (fragment:=boolFrag (natOpDeps c)) (t:=boolName); try assumption.
    exact (bool_typed (natOpDeps c) env d g hn hslots hPins htrue hfalse).
  - apply equation_typed with (fragment:=natFrag (natOpDeps c)) (t:=natName); try assumption.
    exact (nat_typed (natOpDeps c) env d g hn hslots hPins).
Qed.
End NatWfStatements.
Print Assumptions NatWfStatements.all_statements.
Print Assumptions NatWfStatements.all_typed.
