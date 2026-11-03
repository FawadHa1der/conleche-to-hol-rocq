(** Installation-time structural Nat guards and recurrence certification.
    Self references are replaced by the stored value and compared in the
    PRE-insertion environment, so the operation cannot certify itself by
    using its native literal fast path. WF operation pin sets are separate. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From ConLeche Require Import Syntax Semantics CoreLiterals CoreNative BlockInstall.
Import ListNotations.
Unset Implicit Arguments.
Module NatOperationChecks.
Import BlockInstallation CoreLiterals CoreNative.
Definition natOpDeps c :=
  if Name_eqb c natPredName then [natPredName] else
  if Name_eqb c natAddName then [natAddName] else
  if Name_eqb c natSubName then [natPredName;natSubName] else
  if Name_eqb c natMulName then [natAddName;natMulName] else
  if Name_eqb c natPowName then [natAddName;natMulName;natPowName] else
  if Name_eqb c natBeqName then [natBeqName] else
  if Name_eqb c natBleName then [natBleName] else
  if Name_eqb c natDivName then [natPredName;natSubName;natBleName;natDivName] else
  if Name_eqb c natModName then [natPredName;natSubName;natBleName;natModName] else
  if Name_eqb c natGcdName then [natBleName;natModName;natGcdName] else
  if Name_eqb c natLandName then [natAddName;natMulName;natBleName;natDivName;natModName;natLandName] else
  if Name_eqb c natLorName then [natAddName;natSubName;natMulName;natBleName;natDivName;natModName;natLorName] else
  if Name_eqb c natXorName then [natAddName;natMulName;natBleName;natDivName;natModName;natXorName] else
  if Name_eqb c natShiftLeftName then [natSubName;natMulName;natBleName;natShiftLeftName] else
  if Name_eqb c natShiftRightName then [natSubName;natBleName;natDivName;natShiftRightName] else [].
Definition app1 n a := EApp (EConst n []) a.
Definition app2 n a b := EApp (app1 n a) b.
Definition natOpEquations d c : list (Expr*Expr) :=
  let x:=EFVar d (EConst natName []) in let y:=EFVar (d+1) (EConst natName []) in
  let z:=EConst natZeroName [] in let s:=app1 natSuccName in
  let bT:=EConst boolTrueName [] in let bF:=EConst boolFalseName [] in
  if Name_eqb c natPredName then [(app1 c z,z);(app1 c (s x),x)] else
  if Name_eqb c natAddName then [(app2 c x z,x);(app2 c x (s y),s (app2 c x y))] else
  if Name_eqb c natSubName then [(app2 c x z,x);(app2 c x (s y),app1 natPredName (app2 c x y))] else
  if Name_eqb c natMulName then [(app2 c x z,z);(app2 c x (s y),app2 natAddName (app2 c x y) x)] else
  if Name_eqb c natPowName then [(app2 c x z,s z);(app2 c x (s y),app2 natMulName (app2 c x y) x)] else
  if Name_eqb c natBeqName then [(app2 c z z,bT);(app2 c z (s y),bF);(app2 c (s x) z,bF);(app2 c (s x) (s y),app2 c x y)] else
  if Name_eqb c natBleName then [(app2 c z y,bT);(app2 c (s x) z,bF);(app2 c (s x) (s y),app2 c x y)] else [].
Definition natOpGuard env c := natLitSupported env &&
  forallb (fun n=>match Env_find env n with Some (CIDefn cv _ _)=>match cv_lparams cv with []=>true|_=>false end|_=>false end) (natOpDeps c) &&
  (if Name_eqb c natBeqName || Name_eqb c natBleName || Name_mem c natDivModNames
   then monoConstType (Env_find env boolTrueName) (EConst boolName []) &&
        monoConstType (Env_find env boolFalseName) (EConst boolName []) else true).
Fixpoint substConst0 n r e := match e with
  | EConst c us=>if Name_eqb c n && match us with []=>true|_=>false end then r else e
  | EApp f a=>EApp (substConst0 n r f) (substConst0 n r a) | _=>e end.
Fixpoint substConstAll n r e := match e with
  | EConst c us=>if Name_eqb c n && match us with []=>true|_=>false end then r else e
  | EApp a b=>EApp (substConstAll n r a) (substConstAll n r b)
  | ELam a b=>ELam (substConstAll n r a) (substConstAll n r b)
  | EForall a b=>EForall (substConstAll n r a) (substConstAll n r b)
  | ELet a b c=>ELet (substConstAll n r a) (substConstAll n r b) (substConstAll n r c)
  | EProj sn i e=>EProj sn i (substConstAll n r e) | _=>e end.
Definition natOpCod env c e :=
  if Name_eqb c natBeqName || Name_eqb c natBleName then eqExpr e (EConst boolName []) &&
    monoConstType (Env_find env boolName) (ESort (LSucc LZero)) else eqExpr e (EConst natName []).
Definition natOpTyPinned env c ty :=
  if Name_eqb c natPredName then match ty with EForall dom body=>eqExpr dom (EConst natName []) && natOpCod env c body|_=>false end
  else match ty with EForall dom (EForall dom2 body)=>
    eqExpr dom (EConst natName []) && eqExpr dom2 (EConst natName []) && natOpCod env c body|_=>false end.
Definition natOpStoredOk env n := match Env_find env n with
  | Some (CIDefn cv _ _) => (match cv_lparams cv with []=>true|_=>false end) && natOpTyPinned env n (cv_type cv)
  | _=>false end.
Fixpoint certifyNatEqs ops env equations : Result bool := match equations with
  | []=>ret true | (a,b)::rest=>ok<-opDefEq ops env 2 a b;; if ok then certifyNatEqs ops env rest else ret false end.
Definition checkStructural ops env env2 c : Result unit :=
  if Name_mem c natOpNames then
    guard (natOpGuard env2 c && forallb (natOpStoredOk env2) (natOpDeps c)) Unsupported NativeNatUnsupported ;;
    match Env_find env2 c with
    | Some (CIDefn _ value _) =>
      ok <- certifyNatEqs ops env (map (fun ab=>(substConst0 c value (fst ab),substConst0 c value (snd ab))) (natOpEquations 0 c)) ;;
      guard ok Unsupported NativeNatUnsupported
    | _=>fail Internal NativeNatUnsupported end
  else ret tt.
Theorem certify_inv : forall ops env equations, certifyNatEqs ops env equations=ret true ->
  Forall (fun ab=>opDefEq ops env 2 (fst ab) (snd ab)=ret true) equations.
Proof.
  intros ops env equations; induction equations as [|[a b]rest ih]; intro h; [constructor|].
  cbn [certifyNatEqs] in h; apply bind_ok in h as [ok [hc h]]; destruct ok; [|discriminate].
  constructor; [exact hc|apply ih; exact h].
Qed.
Theorem structural_inv : forall ops env env2 c,
  Name_mem c natOpNames=true -> checkStructural ops env env2 c=ret tt ->
  natOpGuard env2 c=true /\ forallb (natOpStoredOk env2) (natOpDeps c)=true /\
  exists cv value hint, Env_find env2 c=Some (CIDefn cv value hint) /\
    Forall (fun ab=>opDefEq ops env 2 (substConst0 c value (fst ab)) (substConst0 c value (snd ab))=ret true) (natOpEquations 0 c).
Proof.
  intros ops env env2 c hc h; unfold checkStructural in h; rewrite hc in h.
  apply bind_ok in h as [[] [hg h]]; apply guard_ok in hg as [hg _]; apply andb_true_iff in hg as [hg hp].
  split; [exact hg|split; [exact hp|]].
  destruct (Env_find env2 c) as [ci|] eqn:hfind; [|discriminate].
  destruct ci as [cv|cv value hint|cv|cv caps|cv np nf|cv major prefix rules]; try discriminate.
  apply bind_ok in h as [ok [he h]]; apply guard_ok in h as [h _]; subst ok.
  exists cv,value,hint; split; [reflexivity|].
  apply certify_inv in he; rewrite Forall_map in he; exact he.
Qed.
Example self_substitution_replaces_only_empty_levels : forall c v,
  substConst0 c v (EConst c [])=v /\ substConst0 c v (EConst c [LZero])=EConst c [LZero].
Proof. intros; cbn [substConst0]; rewrite Name_eqb_refl; auto. Qed.
Lemma structural_self_dependency : forall c, Name_mem c natOpNames=true -> In c (natOpDeps c).
Proof.
  intros c hc; unfold natOpNames in hc; cbn [Name_mem] in hc.
  repeat (apply orb_true_iff in hc; destruct hc as [hc|hc]); try discriminate;
    apply Name_eqb_eq in hc; subst c; vm_compute; auto.
Qed.
Theorem structural_pins : forall ops env env2 c,
  Name_mem c natOpNames=true -> checkStructural ops env env2 c=ret tt ->
  natOpGuard env2 c=true /\ natOpStoredOk env2 c=true.
Proof.
  intros ops env env2 c hc h; destruct (structural_inv ops env env2 c hc h) as [hg [hp rest]].
  split; [exact hg|apply forallb_forall with (x:=c) in hp; [exact hp|apply structural_self_dependency; exact hc]].
Qed.
End NatOperationChecks.
Print Assumptions NatOperationChecks.structural_inv.
Print Assumptions NatOperationChecks.structural_pins.
