(** Pure class reader, generated recursor types/rules, and rule installation.
    Sources: Inductives/{ClassRead,GenRec,RecCheck,BlockRec}.lean.
    Exported rule right-hand sides are never inputs to [classGenRule].
    Validation of the classes and generated syntax is a separate stage. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From ConLeche Require Import Syntax LevelCompare BlockParts BlockInstall BlockPositivity.
Import ListNotations.
Unset Implicit Arguments.
Module BlockRecursors.
Import BlockInstallation BlockPositivity.
Module B := InductiveBlocks.
Notation "x <~ a ;; b" := (optionBind a (fun x => b)) (at level 100, a at next level, right associativity).
Definition defaultExpr := EBVar 0.
Record ClassKey := mkClassKey { classInd : Name; classLevels : list Level; classArgs : list Expr }.
Inductive ClassSlot := Motive (key : ClassKey) | Minor (cls : nat) (ctor : Name) (ihs : list (nat*nat)).
Record ClassRead := mkClassRead { readSlots : list ClassSlot; readClasses : list nat }.
Definition defaultSlot := Motive (mkClassKey NAnon [] []).
Definition isMotive slot := match slot with Motive _ => true | _ => false end.
Definition isMinor slot := negb (isMotive slot).
Definition classes rd := filterMap (fun slot => match slot with Motive k => Some k | _ => None end) (readSlots rd).
Definition motiveSlot rd c := nth_error
  (filter (fun s => match nth_error (readSlots rd) s with Some (Motive _) => true | _ => false end) (seq 0 (length (readSlots rd)))) c.
Fixpoint findNatIdx ns n := match ns with [] => None | m::ms =>
  if m =? n then Some 0 else option_map S (findNatIdx ms n) end.
Definition classOfMotiveVar np motPos p := if np <=? p then findNatIdx motPos (p-np) else None.
Definition piResult e := snd (B.piBinders e).
Definition lastOpt {A} (xs : list A) := hd_error (rev xs).
Definition classReadMinor np motPos d dom : option ClassSlot :=
  q <~ openPisAtFvars (length (fst (B.piBinders dom))) dom d ;;
  let '(fvs,concl) := q in
  match getAppFn concl with EFVar p _ =>
    c <~ classOfMotiveVar np motPos p ;;
    a <~ lastOpt (getAppArgs concl) ;;
    match getAppFn a with EConst ctor _ =>
      let ihs := filterMap (fun q =>
        let ty := piResult (fvarTypeD (nth q fvs defaultExpr)) in
        match getAppFn ty with EFVar p' _ =>
          t <~ classOfMotiveVar np motPos p' ;;
          a <~ lastOpt (getAppArgs ty) ;;
          match getAppFn a with EFVar f _ => if d <=? f then Some (f-d,t) else None | _ => None end
        | _ => None end) (seq 0 (length fvs)) in
      Some (Minor c ctor ihs)
    | _ => None end
  | _ => None end.
Fixpoint classReadSlots nPc np n motPos d e : option (list ClassSlot) :=
  match n,e with 0,_ => Some [] | S n,EForall dom body =>
    slot <~ (match piResult dom with ESort _ =>
      mdom <~ lastOpt (fst (B.piBinders dom)) ;;
      match getAppFn mdom with EConst i us => Some (Motive (mkClassKey i us (firstn (nPc i) (getAppArgs mdom))))
      | _ => None end
    | _ => classReadMinor np motPos d dom end) ;;
    let motPos' := match slot with Motive _ => motPos++[d-np] | _ => motPos end in
    rest <~ classReadSlots nPc np n motPos' (S d) (instantiate1 body (EFVar d dom) 0) ;;
    Some (slot::rest)
  | _,_ => None end.
Definition classRead np nPc recs : option ClassRead :=
  rc0 <~ hd_error recs ;;
  q <~ openPisAtFvars np (cv_type (B.rs_cvR rc0)) 0 ;;
  slots <~ classReadSlots nPc np (B.rs_rP rc0-np) [] np (snd q) ;;
  let motPos := filter (fun s => match nth_error slots s with Some (Motive _) => true | _ => false end) (seq 0 (length slots)) in
  cls <~ optionMapM (fun rc =>
    q <~ openPisAtFvars (S (B.rs_mI rc)) (cv_type (B.rs_cvR rc)) 0 ;;
    match getAppFn (snd q) with EFVar p _ => classOfMotiveVar np motPos p | _ => None end) recs ;;
  Some (mkClassRead slots cls).
Record TargetMajor := mkTargetMajor {
  majorInd : Name; majorLevels : list Level; majorArgs : list Expr;
  majorNumParams : nat; majorNumIndices : nat; majorCtors : list (ConstantVal*nat);
  majorMember : option nat; majorNfs : list NestCtorNf; majorOpeners : list Expr
}.
Definition defaultMajor := mkTargetMajor NAnon [] [] 0 0 [] None [] [].
Inductive ClassField := FieldOrdinary | FieldRecursive (cls tele : nat).
Record ClassCtor := mkClassCtor {
  ctorVal : ConstantVal; ctorNumFields : nat; ctorKinds : list ClassField;
  ctorDeclared : Expr; ctorWalked : Expr
}.
Record ClassGen := mkClassGen {
  genNumParams : nat; genParams : list Expr; genClasses : list TargetMajor;
  genFormerTys : list Expr; genSlots : list ClassSlot; genCtors : list (list ClassCtor);
  genElim : Level; genPrefix : list Expr
}.
Fixpoint closeLams bs i body := match bs with [] => body | dom::bs =>
  ELam dom (abstract1 (closeLams bs (S i) body) i 0) end.
Definition slotVar g s := EFVar (genNumParams g+s) (ESort LZero).
Definition motVar g c := slotVar g (match motiveSlot (mkClassRead (genSlots g) []) c with Some s => s | None => 0 end).
Definition genMajor g c d : option (list Expr * Expr) :=
  let ci := nth c (genClasses g) defaultMajor in
  ty <~ instPisWith (majorArgs ci) (nth c (genFormerTys g) defaultExpr) ;;
  q <~ openPisAtFvars (majorNumIndices ci) ty d ;;
  Some (fst q,mkAppN (EConst (majorInd ci) (majorLevels ci)) (majorArgs ci++fst q)).
Definition motiveTy g c d : option Expr :=
  q <~ genMajor g c d ;;
  Some (closeTelescope (map fvarTypeD (fst q)) d (EForall (snd q) (ESort (genElim g)))).
Definition ihParts g t tele w d : option (list Expr * list Expr) :=
  q <~ openPisAtFvars tele w d ;;
  Some (fst q,skipn (majorNumParams (nth t (genClasses g) defaultMajor)) (getAppArgs (snd q))).
Fixpoint targetPiDomsWith xs e : option (list Expr) :=
  match xs,e with [],_ => Some [] | x::xs,EForall d b =>
    option_map (cons d) (targetPiDomsWith xs (instantiate1 b x 0)) | _,_ => None end.
Definition minorTy g c x d : option Expr :=
  let ci := nth c (genClasses g) defaultMajor in
  q <~ openPisAtFvars (ctorNumFields x) (ctorDeclared x) d ;;
  let '(fvs,res) := q in
  ws <~ targetPiDomsWith fvs (ctorWalked x) ;;
  let recs := filterMap (fun i => match nth i (ctorKinds x) FieldOrdinary with
    FieldRecursive t tele => Some (i,(t,tele)) | FieldOrdinary => None end) (seq 0 (ctorNumFields x)) in
  ihs <~ optionMapM (fun l =>
    let '(i,(t,tele)) := nth l recs (0,(0,0)) in
    let e := d+ctorNumFields x+l in
    q <~ ihParts g t tele (nth i ws defaultExpr) e ;;
    Some (closeTelescope (map fvarTypeD (fst q)) e
      (mkAppN (motVar g t) (snd q++[mkAppN (nth i fvs defaultExpr) (fst q)])))) (seq 0 (length recs)) ;;
  let concl := mkAppN (motVar g c) (skipn (majorNumParams ci) (getAppArgs res) ++
    [mkAppN (EConst (cv_name (ctorVal x)) (majorLevels ci)) (majorArgs ci++fvs)]) in
  Some (closeTelescope (map fvarTypeD fvs++ihs) d concl).
Definition prefixBinders g : option (list Expr) :=
  bs <~ optionMapM (fun s =>
    let d := genNumParams g+s in
    match nth s (genSlots g) defaultSlot with
    | Motive _ =>
      let c := length (filter (fun s' => isMotive (nth s' (genSlots g) defaultSlot)) (seq 0 s)) in
      motiveTy g c d
    | Minor c ctor _ =>
      x <~ find (fun x => Name_eqb (cv_name (ctorVal x)) ctor) (nth c (genCtors g) []) ;;
      minorTy g c x d end) (seq 0 (length (genSlots g))) ;;
  Some (map fvarTypeD (genParams g)++bs).
Definition classGenRecTy g c : option Expr :=
  let pre := genPrefix g in let rp := length pre in
  q <~ genMajor g c rp ;;
  let '(ifs,maj) := q in let t := EFVar (rp+length ifs) maj in
  Some (closeTelescope (pre++map fvarTypeD ifs++[maj]) 0 (mkAppN (motVar g c) (ifs++[t]))).
Fixpoint optionFilterMapM {A D} (f : A -> option (option D)) xs : option (list D) :=
  match xs with [] => Some [] | x::xs =>
    q <~ f x ;; ys <~ optionFilterMapM f xs ;;
    Some (match q with Some y => y::ys | None => ys end) end.
Definition classGenRule g recOf rlvls c x : option Expr :=
  let pre := genPrefix g in let rp := length pre in
  q <~ find (fun p => match snd p with Minor c' ctor _ => (c' =? c) && Name_eqb ctor (cv_name (ctorVal x)) | _ => false end)
    (combine (seq 0 (length (genSlots g))) (genSlots g)) ;;
  let s := fst q in
  q <~ openPisAtFvars (ctorNumFields x) (ctorDeclared x) rp ;;
  let fvs := fst q in
  ws <~ targetPiDomsWith fvs (ctorWalked x) ;;
  let pvars := map (fun i => if i <? genNumParams g then nth i (genParams g) defaultExpr else slotVar g (i-genNumParams g)) (seq 0 rp) in
  ihs <~ optionFilterMapM (fun i =>
    match nth i (ctorKinds x) FieldOrdinary with
    | FieldOrdinary => Some None
    | FieldRecursive t tele =>
      let f := nth i fvs defaultExpr in
      q <~ ihParts g t tele (nth i ws defaultExpr) (rp+ctorNumFields x) ;;
      r <~ recOf t ;;
      Some (Some (closeLams (map fvarTypeD (fst q)) (rp+ctorNumFields x)
        (mkAppN (EConst r rlvls) (pvars++snd q++[mkAppN f (fst q)])))) end) (seq 0 (ctorNumFields x)) ;;
  Some (closeLams (pre++map fvarTypeD fvs) 0 (mkAppN (slotVar g s) (fvs++ihs))).
Definition blockLargeElimAllowed p nested := UniverseCompare.isNeverZero (B.bs_resSort p) ||
  (B.bs_large p && (B.blockK p =? 1) && negb nested && ((B.numCtors p =? 0) || (B.numCtors p =? 1))).
Definition structElimLevel elim (large : bool) := if large then LParam elim else LZero.
Definition recRuleKOf find ctor :=
  match find ctor with Some (CICtor cv _ nf) =>
    match getAppFn (piResult (cv_type cv)) with EConst t _ =>
      match find t with Some (CIInd _ caps) => caps_ruleK caps && (nf =? 0) | _ => false end
    | _ => false end | _ => false end.
Definition recRuleEtaOf find ctor :=
  match find ctor with Some (CICtor cv _ _) =>
    match getAppFn (piResult (cv_type cv)) with EConst t _ =>
      match find t with Some (CIInd tv caps) => caps_eta caps && Name_eqb (caps_etaCtor caps) ctor && list_Name_eqb (cv_lparams cv) (cv_lparams tv)
      | _ => false end | _ => false end | _ => false end.
Fixpoint sumRules find np cs rhss := match cs,rhss with
  | (cv,nf)::cs,rhs::rhss => mkRecRule (cv_name cv) nf np FirePlain rhs
      (recRuleKOf find (cv_name cv)) (recRuleEtaOf find (cv_name cv)) :: sumRules find np cs rhss
  | _,_ => [] end.
Fixpoint abstractPrefix k c e := match k with 0 => e | S k => abstractPrefix k (S c) (abstract1 e k c) end.
Definition auxRuleFire m rp := FireNested (majorLevels m) (map (abstractPrefix rp 0) (majorArgs m)).
Definition tgtStoredRules find (cv : ConstantVal) rp m rhss :=
  let rules := sumRules find (majorNumParams m) (majorCtors m) rhss in
  match majorMember m with
  | Some _ => rules
  | None => map (fun rl => mkRecRule (rr_ctor rl) (rr_nfields rl) (rr_ctorParams rl)
      (auxRuleFire m rp) (rr_rhs rl) (rr_k rl) (rr_eta rl)) rules end.
Fixpoint consBlockRecsT find p i out env :=
  match out with [] => env | (cv,(m,rhss))::rest =>
    consBlockRecsT find p (S i) rest
      (mkEnv (CIRec cv (B.majorIdxAt p i) (B.rulePrefixAt p i)
        (tgtStoredRules find cv (B.rulePrefixAt p i) m rhss) :: env_consts env) (env_tables env)) end.
End BlockRecursors.
