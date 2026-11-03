(** Native Nat reduction from Kernel/Core/CoreDefs. The reduction-time test
    is the stored-definition capability, as upstream; certifying those named
    definitions at installation remains a separate semantic obligation. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat NArith.BinNat.
From ConLeche Require Import Syntax BlockInstall CoreLiterals.
Import ListNotations.
Unset Implicit Arguments.
Module CoreNative.
Import BlockInstallation CoreLiterals.
Definition natPredName := NStr natName [112;114;101;100].
Definition natAddName := NStr natName [97;100;100].
Definition natSubName := NStr natName [115;117;98].
Definition natMulName := NStr natName [109;117;108].
Definition natPowName := NStr natName [112;111;119].
Definition natBeqName := NStr natName [98;101;113].
Definition natBleName := NStr natName [98;108;101].
Definition natGcdName := NStr natName [103;99;100].
Definition natLandName := NStr natName [108;97;110;100].
Definition natLorName := NStr natName [108;111;114].
Definition natXorName := NStr natName [120;111;114].
Definition natShiftLeftName := NStr natName [115;104;105;102;116;76;101;102;116].
Definition natShiftRightName := NStr natName [115;104;105;102;116;82;105;103;104;116].
Definition boolName := NStr NAnon [66;111;111;108].
Definition boolTrueName := NStr boolName [116;114;117;101].
Definition boolFalseName := NStr boolName [102;97;108;115;101].
Definition natOpNames := [natPredName;natAddName;natSubName;natMulName;natPowName;natBeqName;natBleName].
Definition natDivModNames := [natDivName;natModName;natGcdName;natLandName;natLorName;natXorName;natShiftLeftName;natShiftRightName].
Definition natOpWfNames := natDivModNames.
Definition binaryNames := [natAddName;natSubName;natMulName;natPowName;natBeqName;natBleName;
  natDivName;natModName;natGcdName;natLandName;natLorName;natXorName;natShiftLeftName;natShiftRightName].
Definition natOpStored env c := match Env_find env c with Some (CIDefn _ _ _) => true | _ => false end.
Definition natOpResult c a b : option Expr :=
  if Name_eqb c natPredName then Some (ELit (LitNat (a-1))) else
  if Name_eqb c natAddName then Some (ELit (LitNat (a+b))) else
  if Name_eqb c natSubName then Some (ELit (LitNat (a-b))) else
  if Name_eqb c natMulName then Some (ELit (LitNat (a*b))) else
  if Name_eqb c natPowName then
    if N.ltb 16777216%N (N.of_nat b) then None else Some (ELit (LitNat (Nat.pow a b))) else
  if Name_eqb c natDivName then Some (ELit (LitNat (Nat.div a b))) else
  if Name_eqb c natModName then Some (ELit (LitNat (Nat.modulo a b))) else
  if Name_eqb c natGcdName then Some (ELit (LitNat (Nat.gcd a b))) else
  if Name_eqb c natLandName then Some (ELit (LitNat (Nat.land a b))) else
  if Name_eqb c natLorName then Some (ELit (LitNat (Nat.lor a b))) else
  if Name_eqb c natXorName then Some (ELit (LitNat (Nat.lxor a b))) else
  if Name_eqb c natShiftLeftName then Some (ELit (LitNat (Nat.shiftl a b))) else
  if Name_eqb c natShiftRightName then Some (ELit (LitNat (Nat.shiftr a b))) else
  if Name_eqb c natBeqName then Some (EConst (if a =? b then boolTrueName else boolFalseName) []) else
  if Name_eqb c natBleName then Some (EConst (if a <=? b then boolTrueName else boolFalseName) []) else None.
Definition reduceNat ops env depth e : Result (option Expr) := match e with
  | EApp (EConst c []) a =>
    if Name_eqb c natSuccName && natLitSupported env then
      a' <- opWhnf ops env depth a ;;
      match rawNatLit a' with Some n => ret (Some (ELit (LitNat (n+1)))) | None => ret None end
    else ret None
  | EApp (EApp (EConst c []) a) b =>
    if Name_mem c binaryNames && natOpStored env c then
      a' <- opWhnf ops env depth a ;;
      match rawNatLit a' with
      | Some n1 => b' <- opWhnf ops env depth b ;;
        match rawNatLit b' with Some n2 => ret (natOpResult c n1 n2) | None => ret None end
      | None => ret None end
    else if Name_mem c natOpWfNames && natLitSupported env then
      a' <- opWhnf ops env depth a ;;
      match rawNatLit a' with
      | Some _ => b' <- opWhnf ops env depth b ;;
        match rawNatLit b' with Some _ => fail Unsupported NativeNatUnsupported | None => ret None end
      | None => ret None end
    else ret None
  | _ => ret None end.
Theorem first_stuck_skips_second : forall ops env depth c a b a',
  Name_mem c binaryNames = true -> natOpStored env c = true ->
  opWhnf ops env depth a = ret a' -> rawNatLit a' = None ->
  reduceNat ops env depth (EApp (EApp (EConst c []) a) b) = ret None.
Proof. intros; unfold reduceNat; rewrite H,H0; cbn [andb]; rewrite H1; cbn [bind ret]; now rewrite H2. Qed.
Theorem binary_literal_run : forall ops env depth c a b a' b' n1 n2,
  Name_mem c binaryNames = true -> natOpStored env c = true ->
  opWhnf ops env depth a = ret a' -> rawNatLit a' = Some n1 ->
  opWhnf ops env depth b = ret b' -> rawNatLit b' = Some n2 ->
  reduceNat ops env depth (EApp (EApp (EConst c []) a) b) = ret (natOpResult c n1 n2).
Proof. intros; unfold reduceNat; rewrite H,H0; cbn [andb]; rewrite H1; cbn [bind ret]; rewrite H2,H3; cbn [bind ret]; now rewrite H4. Qed.
Theorem missing_capability_declines : forall ops env depth c a b a' b' n1 n2,
  natOpStored env c = false -> Name_mem c natOpWfNames = true -> natLitSupported env = true ->
  opWhnf ops env depth a = ret a' -> rawNatLit a' = Some n1 ->
  opWhnf ops env depth b = ret b' -> rawNatLit b' = Some n2 ->
  reduceNat ops env depth (EApp (EApp (EConst c []) a) b) = fail Unsupported NativeNatUnsupported.
Proof.
  intros; unfold reduceNat; rewrite H,andb_false_r,H0,H1; cbn [andb].
  rewrite H2; cbn [bind ret]; rewrite H3,H4; cbn [bind ret]; now rewrite H5.
Qed.
Theorem pred_has_no_fast_path : forall ops env depth a,
  reduceNat ops env depth (EApp (EConst natPredName []) a) = ret None.
Proof. reflexivity. Qed.
Theorem pow_limit : forall a b, (16777216 < N.of_nat b)%N -> natOpResult natPowName a b = None.
Proof.
  intros a b h; change ((if N.ltb 16777216%N (N.of_nat b) then None else Some (ELit (LitNat (Nat.pow a b)))) = None).
  apply N.ltb_lt in h; now rewrite h.
Qed.
Example div_zero : natOpResult natDivName 8 0 = Some (ELit (LitNat 0)).
Proof. reflexivity. Qed.
Example mod_zero : natOpResult natModName 8 0 = Some (ELit (LitNat 8)).
Proof. reflexivity. Qed.
End CoreNative.
Print Assumptions CoreNative.first_stuck_skips_second.
Print Assumptions CoreNative.missing_capability_declines.
