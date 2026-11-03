(** Exact raw pinned Nat and Quot blocks, from Kernel/Basis/{Nat,Quot}.lean.
    Recursor fields here are parse placeholders; the stored-rule fields
    must be computed by installation, as in upstream BasisGen. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax LevelCompare.
Import ListNotations.
Module BasisSyntax.
Definition u := LParam uParamName.
Definition v := LParam vParamName.
Definition natT := EConst natName [].
Definition prop := ESort LZero.
Definition type1 := ESort (LSucc LZero).
Definition ap2 f a b := EApp (EApp f a) b.
Definition ap3 f a b c := EApp (ap2 f a b) c.
Definition ap4 f a b c d := EApp (ap3 f a b c) d.
Definition rule ctor fields rhs := mkRecRule ctor fields 0 FirePlain rhs false false.
Definition sortDatum l := match UniverseCompare.zeronessOf l with
  | UniverseCompare.Never => None | UniverseCompare.IfAllZero ns => Some ns end.
Definition defaultCaps := mkIndCaps false NAnon 0 0 false 0 false.

Definition falseRaw := CIInd (mkConstantVal falseName [] prop)
  (mkIndCapsAll false NAnon 0 0 false 0 false (Some []) [falseName] 0 []).
Definition emptyRaw := CIInd (mkConstantVal emptyName [] type1)
  (mkIndCapsAll false NAnon 0 0 false 0 false (sortDatum (LSucc LZero)) [emptyName] 0 []).
Definition zeroRecRaw carrier recursor := CIRec (mkConstantVal recursor [uParamName]
  (EForall (EForall (EConst carrier []) (ESort u))
    (EForall (EConst carrier []) (EApp (EBVar 1) (EBVar 0))))) 1 1 [].
Definition falseRecRaw := zeroRecRaw falseName falseRecName.
Definition emptyRecRaw := zeroRecRaw emptyName emptyRecName.
Definition falseBasis := [falseRaw;falseRecRaw].
Definition emptyBasis := [emptyRaw;emptyRecRaw].

Definition eqRaw := CIInd (mkConstantVal eqName [uParamName]
  (EForall (ESort u) (EForall (EBVar 0) (EForall (EBVar 1) prop))))
  (mkIndCapsAll false NAnon 0 0 false 0 true (Some []) [eqName] 2 [eqReflName]).

Definition u1Name := NStr NAnon [117;95;49].
Definition u1 := LParam u1Name.
Definition eqReflRaw := CICtor (mkConstantVal eqReflName [uParamName]
  (EForall (ESort u) (EForall (EBVar 0)
    (ap3 (EConst eqName [u]) (EBVar 1) (EBVar 0) (EBVar 0))))) 2 0.
Definition eqRecMotive := EForall (EBVar 1)
  (EForall (ap3 (EConst eqName [u]) (EBVar 2) (EBVar 1) (EBVar 0)) (ESort u1)).
Definition eqRecMinor := ap2 (EBVar 0) (EBVar 1)
  (ap2 (EConst eqReflName [u]) (EBVar 2) (EBVar 1)).
Definition eqRecRaw := CIRec (mkConstantVal eqRecName [u1Name;uParamName]
  (EForall (ESort u) (EForall (EBVar 0) (EForall eqRecMotive (EForall eqRecMinor
    (EForall (EBVar 3) (EForall (ap3 (EConst eqName [u]) (EBVar 4) (EBVar 3) (EBVar 0))
      (ap2 (EBVar 3) (EBVar 1) (EBVar 0))))))))) 5 4
  [rule eqReflName 0 (ELam (ESort u) (ELam (EBVar 0) (ELam eqRecMotive (ELam eqRecMinor (EBVar 0)))))].
Definition eqRecStored := match eqRecRaw with
  | CIRec cv mi rp [r] => CIRec cv mi rp
      [mkRecRule (rr_ctor r) (rr_nfields r) 2 FirePlain (rr_rhs r) true false]
  | other => other end.
Definition eqBasis := [eqRaw;eqReflRaw;eqRecRaw].

Definition natRaw := CIInd (mkConstantVal natName [] type1)
  (mkIndCapsAll false NAnon 0 0 false 0 false (sortDatum (LSucc LZero))
    [natName] 0 [natZeroName;natSuccName]).
Definition natZeroRaw := CICtor (mkConstantVal natZeroName [] natT) 0 0.
Definition natSuccRaw := CICtor (mkConstantVal natSuccName [] (EForall natT natT)) 0 1.
Definition natRecMotive := EForall natT (ESort u).
Definition natRecSucc := EForall natT
  (EForall (EApp (EBVar 2) (EBVar 0))
    (EApp (EBVar 3) (EApp (EConst natSuccName []) (EBVar 1)))).
Definition natRecRaw := CIRec
  (mkConstantVal natRecName [uParamName]
    (EForall natRecMotive (EForall (EApp (EBVar 0) (EConst natZeroName []))
      (EForall natRecSucc (EForall natT (EApp (EBVar 3) (EBVar 0))))))) 3 3
  [rule natZeroName 0
    (ELam natRecMotive (ELam (EApp (EBVar 0) (EConst natZeroName []))
      (ELam natRecSucc (EBVar 1))));
   rule natSuccName 1
    (ELam natRecMotive (ELam (EApp (EBVar 0) (EConst natZeroName []))
      (ELam natRecSucc (ELam natT
        (ap2 (EBVar 1) (EBVar 0)
          (ap4 (EConst natRecName [u]) (EBVar 3) (EBVar 2) (EBVar 1) (EBVar 0)))))))].
Definition natBasis := [natRaw;natZeroRaw;natSuccRaw;natRecRaw].
Definition addConstant ci env := mkEnv (ci :: env_consts env) (env_tables env).
Definition falseFormerEnv env := addConstant falseRaw env.
Definition falseInstalledEnv env := addConstant falseRecRaw (falseFormerEnv env).
Definition emptyFormerEnv env := addConstant emptyRaw env.
Definition emptyInstalledEnv env := addConstant emptyRecRaw (emptyFormerEnv env).
Definition eqFormerEnv env := addConstant eqRaw env.
Definition eqReflEnv env := addConstant eqReflRaw (eqFormerEnv env).
Definition eqInstalledEnv env := addConstant eqRecStored (eqReflEnv env).
Definition natFormerEnv env := addConstant natRaw env.
Definition natZeroEnv env := addConstant natZeroRaw (natFormerEnv env).
Definition natSuccEnv env := addConstant natSuccRaw (natZeroEnv env).
Definition natInstalledEnv env := addConstant natRecRaw (natSuccEnv env).

Definition quotRel := EForall (EBVar 0) (EForall (EBVar 1) prop).
Definition quotRaw := CIInd
  (mkConstantVal quotName [uParamName] (EForall (ESort u) (EForall quotRel (ESort u))))
  (mkIndCapsAll false NAnon 0 0 false 0 false (sortDatum u) [] 0 []).
Definition quotMkRaw := CICtor
  (mkConstantVal quotMkName [uParamName] (EForall (ESort u) (EForall quotRel
    (EForall (EBVar 1) (ap2 (EConst quotName [u]) (EBVar 2) (EBVar 1)))))) 2 1.
Definition quotLiftF := EForall (EBVar 2) (EBVar 1).
Definition quotLiftH := EForall (EBVar 3) (EForall (EBVar 4)
  (EForall (ap2 (EBVar 4) (EBVar 1) (EBVar 0))
    (ap3 (EConst eqName [v]) (EBVar 4) (EApp (EBVar 3) (EBVar 2)) (EApp (EBVar 3) (EBVar 1))))).
Definition quotLiftRaw := CIRec
  (mkConstantVal quotLiftName [uParamName;vParamName]
    (EForall (ESort u) (EForall quotRel (EForall (ESort v)
      (EForall quotLiftF (EForall quotLiftH
        (EForall (ap2 (EConst quotName [u]) (EBVar 4) (EBVar 3)) (EBVar 3)))))))) 5 5
  [rule quotMkName 1
    (ELam (ESort u) (ELam quotRel (ELam (ESort v) (ELam quotLiftF (ELam quotLiftH
      (ELam (EBVar 4) (EApp (EBVar 2) (EBVar 0))))))))].
Definition quotIndMotive := EForall (ap2 (EConst quotName [u]) (EBVar 1) (EBVar 0)) prop.
Definition quotIndMk := EForall (EBVar 2)
  (EApp (EBVar 1) (ap3 (EConst quotMkName [u]) (EBVar 3) (EBVar 2) (EBVar 0))).
Definition quotIndRaw := CIRec
  (mkConstantVal quotIndName [uParamName] (EForall (ESort u) (EForall quotRel
    (EForall quotIndMotive (EForall quotIndMk
      (EForall (ap2 (EConst quotName [u]) (EBVar 3) (EBVar 2)) (EApp (EBVar 2) (EBVar 0)))))))) 4 4
  [rule quotMkName 1 (ELam (ESort u) (ELam quotRel (ELam quotIndMotive
    (ELam quotIndMk (ELam (EBVar 3) (EApp (EBVar 1) (EBVar 0)))))))].
Definition quotSoundRaw := CIAxiom (mkConstantVal quotSoundName [uParamName]
  (EForall (ESort u) (EForall quotRel (EForall (EBVar 1) (EForall (EBVar 2)
    (EForall (ap2 (EBVar 2) (EBVar 1) (EBVar 0))
      (ap3 (EConst eqName [u])
        (ap2 (EConst quotName [u]) (EBVar 4) (EBVar 3))
        (ap3 (EConst quotMkName [u]) (EBVar 4) (EBVar 3) (EBVar 2))
        (ap3 (EConst quotMkName [u]) (EBVar 4) (EBVar 3) (EBVar 1))))))))).
Definition quotBasis := [quotRaw;quotMkRaw;quotLiftRaw;quotIndRaw;quotSoundRaw].

Definition pinRuleParams n r := mkRecRule (rr_ctor r) (rr_nfields r) n
  (rr_fire r) (rr_rhs r) (rr_k r) (rr_eta r).
Definition pinRecParams n ci := match ci with
  | CIRec cv mi rp rules => CIRec cv mi rp (map (pinRuleParams n) rules)
  | _ => ci end.
Definition quotLiftStored := pinRecParams 2 quotLiftRaw.
Definition quotIndStored := pinRecParams 2 quotIndRaw.
Definition quotFormerEnv env := addConstant quotRaw env.
Definition quotMkEnv env := addConstant quotMkRaw (quotFormerEnv env).
Definition quotLiftEnv env := addConstant quotLiftStored (quotMkEnv env).
Definition quotIndEnv env := addConstant quotIndStored (quotLiftEnv env).
Definition quotInstalledEnv env := addConstant quotSoundRaw (quotIndEnv env).

Lemma natBasis_names : map ci_name natBasis = [natName;natZeroName;natSuccName;natRecName].
Proof. reflexivity. Qed.
Lemma quotBasis_names : map ci_name quotBasis = [quotName;quotMkName;quotLiftName;quotIndName;quotSoundName].
Proof. reflexivity. Qed.
Lemma raw_rec_fields : forall ctor fields rhs,
  rr_ctorParams (rule ctor fields rhs) = 0 /\ rr_fire (rule ctor fields rhs) = FirePlain /\
  rr_k (rule ctor fields rhs) = false /\ rr_eta (rule ctor fields rhs) = false.
Proof. intros; repeat split; reflexivity. Qed.
End BasisSyntax.
