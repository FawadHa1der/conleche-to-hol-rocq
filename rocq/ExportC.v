(** Complete record reconstruction for the pinned ExportC frontend.
    The error constructors retain the upstream distinction between malformed
    references, invalid redundant metadata, and positively declined features. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import Syntax Frontend ScanTypes Scan LevelCompare.
Import ListNotations ScanTypes.
Set Implicit Arguments.
Module ExportC.
Inductive TableKind := Names | Levels | Expressions.
Inductive ParseError := Undefined (table : TableKind) (index : nat)
  | Rebound (table : TableKind) (index : nat)
  | UnknownQuotient (kind : Bytes) | InvalidStringLiteral.
Inductive DeclineReason := UnsafeAxiom | UnsafeOpaque | UnsafeInductive
  | DefinitionSafety (safety : Bytes) | DisagreeingParameters.
Inductive InvalidReason := DuplicateConstructor | ConstructorCount (listed records : nat)
  | MissingConstructor (name : Name)
  | ConstructorIndex (name owner : Name) (actual expected : nat)
  | ConstructorOwner (name actual expected : Name)
  | ConstructorFields (name : Name) (fields params telescope : nat)
  | RecursorParameters (name : Name) (actual expected : nat)
  | RecursorMotives (name : Name) (actual expected : nat)
  | RecursorMinors (name : Name) (actual expected : nat)
  | RecursorK (name : Name) (actual expected : bool)
  | RecursorIndices (name owner : Name) (actual expected params : nat).
Inductive Failure := ParseFailure (error : ParseError)
  | Invalid (reason : InvalidReason) | Declined (reason : DeclineReason)
  | ScanFailure (tag : ErrTag) (remaining : Bytes).
Definition Result (A : Type) := (Failure + A)%type.
Definition bind {A B} (r : Result A) (f : A -> Result B) : Result B :=
  match r with inl e => inl e | inr a => f a end.
Notation "x <- r ;; e" := (bind r (fun x => e)) (at level 100, r at next level, right associativity).
Notation "r >>= f" := (bind r f) (at level 100, right associativity).
Notation "r ;;_ e" := (bind r (fun _ => e)) (at level 100, right associativity).
Fixpoint mapM {A B} (f : A -> Result B) (xs : list A) : Result (list B) :=
  match xs with [] => inr [] | x :: xs => y <- f x ;; ys <- mapM f xs ;; inr (y::ys) end.
Definition lookup {A} (kind : TableKind) (t : list (nat*A)) i : Result A :=
  match table_get t i with Some a => inr a | None => inl (ParseFailure (Undefined kind i)) end.
Record Lk := mkLk { name : nat -> Result Name; level : nat -> Result Level; expr : nat -> Result Expr }.
Definition stateLk st := mkLk (lookup Names (st_names st))
  (lookup Levels (st_levels st)) (lookup Expressions (st_exprs st)).
Definition nameOf (L : Lk) r : Result Name :=
  match r with NRStr pre s => n <- name L pre ;; inr (NStr n s)
    | NRNum pre n => p <- name L pre ;; inr (NNum p n) end.
Definition levelOf (L : Lk) r : Result Level :=
  match r with LRSucc u => u' <- level L u ;; inr (LSucc u')
  | LRMax a b => a' <- level L a ;; b' <- level L b ;; inr (LMax a' b')
  | LRIMax a b => a' <- level L a ;; b' <- level L b ;; inr (LIMax a' b')
  | LRParam n => n' <- name L n ;; inr (LParam n') end.
Definition exprOf (L : Lk) r : Result Expr :=
  match r with
  | ERBvar k => inr (EBVar k)
  | ERSort u => u' <- level L u ;; inr (ESort u')
  | ERConst n us => n' <- name L n ;; us' <- mapM (level L) us ;; inr (EConst n' us')
  | ERApp f a => f' <- expr L f ;; a' <- expr L a ;; inr (EApp f' a')
  | ERLam t b => t' <- expr L t ;; b' <- expr L b ;; inr (ELam t' b')
  | ERForall t b => t' <- expr L t ;; b' <- expr L b ;; inr (EForall t' b')
  | ERLet t v b => t' <- expr L t ;; v' <- expr L v ;; b' <- expr L b ;; inr (ELet t' v' b')
  | ERProj n i s => n' <- name L n ;; s' <- expr L s ;; inr (EProj n' i s')
  | ERNatVal n => inr (ELit (LitNat n))
  | ERStrVal s => match Scan.decodeUTF8 s with Some cs => inr (ELit (LitStr cs))
      | None => inl (ParseFailure InvalidStringLiteral) end
  end.
Definition cvOf (L : Lk) r : Result ConstantVal :=
  n <- name L (cvName r) ;; t <- expr L (cvType r) ;;
  ps <- mapM (name L) (cvLevelParams r) ;; inr (mkConstantVal n ps t).
Definition ruleOf (L : Lk) r : Result RecRule :=
  n <- name L (ruleCtor r) ;; rhs <- expr L (ruleRhs r) ;;
  inr (mkRecRule n (ruleNfields r) 0 FirePlain rhs false false).
Fixpoint indPiTeleLen e := match e with EForall _ b => S (indPiTeleLen b) | _ => 0 end.
Fixpoint piResult e := match e with EForall _ b => piResult b | _ => e end.
Fixpoint piSortTeleLen e : option nat := match e with
  | ESort _ => Some 0 | EForall _ b => option_map S (piSortTeleLen b) | _ => None end.
(** The map insertion in upstream's fold overwrites earlier duplicates. *)
Fixpoint findLastCtor (n : Name) (ns : list Name) (cs : list IndCtorRec) : option IndCtorRec :=
  match ns,cs with n'::ns',c::cs' =>
    match findLastCtor n ns' cs' with Some c' => Some c'
    | None => if Name_eqb n n' then Some c else None end
  | _,_ => None end.
Fixpoint orderTypeCtors (L : Lk) (nPd : nat) (allNames : list Name)
    (allCtors : list IndCtorRec) (owner : Name) (names : list Name) (j : nat) : Result (list IndCtorRec) :=
  match names with [] => inr [] | n::ns =>
    match findLastCtor n allNames allCtors with
    | None => inl (Invalid (MissingConstructor n))
    | Some c =>
      (match ctorCidx c with None => inr tt | Some ci =>
        if Nat.eqb ci j then inr tt else inl (Invalid (ConstructorIndex n owner ci j)) end) ;;_
      (match ctorInduct c with None => inr tt | Some iw =>
        iwn <- name L iw ;; if Name_eqb iwn owner then inr tt
        else inl (Invalid (ConstructorOwner n iwn owner)) end) ;;_
      cty <- expr L (cvType (ctorCV c)) ;;
      if Nat.eqb (nPd + ctorNumFields c) (indPiTeleLen cty) then
        cs <- orderTypeCtors L nPd allNames allCtors owner ns (S j) ;; inr (c::cs)
      else inl (Invalid (ConstructorFields n (ctorNumFields c) nPd (indPiTeleLen cty)))
    end end.
Fixpoint orderCtors L nPd allNames allCtors (owners : list Name) (listed : list (list Name)) : Result (list IndCtorRec) :=
  match owners,listed with owner::os,ns::nss =>
    cs <- orderTypeCtors L nPd allNames allCtors owner ns 0 ;;
    rest <- orderCtors L nPd allNames allCtors os nss ;; inr (cs++rest)
  | _,_ => inr [] end.
Definition kExpected (tys : list Expr) (listed : list (list Name)) (cts : list IndCtorRec) :=
  match tys,listed,cts with [ty],[[_]],[c] =>
    match piResult ty with ESort s => Some (Nat.eqb (ctorNumFields c) 0 && (match UniverseCompare.isEquiv s LZero with Some true => true | _ => false end))
      | _ => None end
  | _,_,_ => Some false end.
Fixpoint validateIndices (rn owner : Name) (params indices : nat) (names : list Name) (types : list Expr) : Result unit :=
  match names,types with n::ns,t::ts =>
    (if Name_eqb n owner then match piSortTeleLen t with
      | Some k => if Nat.eqb (params+indices) k then inr tt
        else inl (Invalid (RecursorIndices rn owner indices (k-params) params))
      | None => inr tt end else inr tt) ;;_
    validateIndices rn owner params indices ns ts
  | _,_ => inr tt end.
Definition validateRec (L : Lk) params nTypes nCtors kE tyNames tyTypes r : Result unit :=
  rn <- name L (cvName (recCV r)) ;;
  if negb (Nat.eqb (recNumParams r) params) then inl (Invalid (RecursorParameters rn (recNumParams r) params)) else
  if negb (Nat.eqb (recNumMotives r) nTypes) then inl (Invalid (RecursorMotives rn (recNumMotives r) nTypes)) else
  if negb (Nat.eqb (recNumMinors r) nCtors) then inl (Invalid (RecursorMinors rn (recNumMinors r) nCtors)) else
  (match kE with Some expected => if Bool.eqb (recK r) expected then inr tt
     else inl (Invalid (RecursorK rn (recK r) expected)) | None => inr tt end) ;;_
  match rn with NStr owner s => if NameComponent_eqb s (bytes "rec") then
    validateIndices rn owner params (recNumIndices r) tyNames tyTypes else inr tt
  | _ => inr tt end.
Definition validateInd (L : Lk) (tys : list IndTypeRec) (cts : list IndCtorRec) (rcs : list IndRecRec) : Result (list IndCtorRec * nat) :=
  if existsb typeIsUnsafe tys then inl (Declined UnsafeInductive) else
  let nPs := map typeNumParams tys in let nPd := hd 0 nPs in
  if negb (forallb (Nat.eqb nPd) nPs) then inl (Declined DisagreeingParameters) else
  tyNames <- mapM (fun t => name L (cvName (typeCV t))) tys ;;
  tyTypes <- mapM (fun t => expr L (cvType (typeCV t))) tys ;;
  listed <- mapM (fun t => mapM (name L) (typeCtors t)) tys ;;
  ctorNames <- mapM (fun c => name L (cvName (ctorCV c))) cts ;;
  let flat := List.concat listed in
  if negb (Name_nodup flat) then inl (Invalid DuplicateConstructor) else
  if negb (Nat.eqb (List.length flat) (List.length cts)) then
    inl (Invalid (ConstructorCount (List.length flat) (List.length cts))) else
  ordered <- orderCtors L nPd ctorNames cts tyNames listed ;;
  let nested := existsb (fun t => negb (Nat.eqb (typeNumNested t) 0)) tys in
  mapM (validateRec L nPd (List.length tys) (List.length ordered)
    (kExpected tyTypes listed ordered) tyNames tyTypes) (if nested then [] else rcs) ;;_
  inr (ordered,nPd).
Definition indBlockOf (L : Lk) (tys : list IndTypeRec) (cts : list IndCtorRec) (rcs : list IndRecRec) nPd : Result Declaration :=
  types <- mapM (fun t => cv <- cvOf L (typeCV t) ;; inr (CIInd cv defaultCaps)) tys ;;
  ctors <- mapM (fun c => cv <- cvOf L (ctorCV c) ;; inr (CICtor cv (ctorNumParams c) (ctorNumFields c))) cts ;;
  recs <- mapM (fun r => rules <- mapM (ruleOf L) (recRules r) ;; cv <- cvOf L (recCV r) ;;
    inr (CIRec cv (recNumParams r + recNumMotives r + recNumMinors r + recNumIndices r)
      (recNumParams r + recNumMotives r + recNumMinors r) rules)) rcs ;;
  inr (DeclInd (types++ctors++recs) nPd).
Definition declOf (L : Lk) d : Result Declaration :=
  match d with
  | DRAx c unsafe => cv <- cvOf L c ;; if unsafe then inl (Declined UnsafeAxiom) else inr (DeclAxiom cv)
  | DRDef c v h safety => cv <- cvOf L c ;; if NameComponent_eqb safety (bytes "safe") then
      vl <- expr L v ;; inr (DeclDefn cv vl (match h with HRAbbrev => HintAbbrev | HROpaque => HintOpaque | HRRegular n => HintRegular n end))
      else inl (Declined (DefinitionSafety safety))
  | DRThm c v => cv <- cvOf L c ;; vl <- expr L v ;; inr (DeclThm cv vl)
  | DROpaque c v unsafe => cv <- cvOf L c ;; if unsafe then inl (Declined UnsafeOpaque) else
      vl <- expr L v ;; inr (DeclOpaque cv vl)
  | DRQuot c kind => cv <- cvOf L c ;;
      (if NameComponent_eqb kind (bytes "type") then inr QType else
       if NameComponent_eqb kind (bytes "ctor") then inr QCtor else
       if NameComponent_eqb kind (bytes "lift") then inr QLift else
       if NameComponent_eqb kind (bytes "ind") then inr QInd else inl (ParseFailure (UnknownQuotient kind))) >>=
      (fun qk => inr (DeclQuot qk cv))
  | DRInd tys cts rcs => ordered <- validateInd L tys cts rcs ;;
      indBlockOf L tys (fst ordered) rcs (snd ordered)
  end.
Definition fresh {A} kind (tab : list (nat*A)) i : Result unit :=
  if table_bound tab i then inl (ParseFailure (Rebound kind i)) else inr tt.
Definition applyLine st (r : ScanTypes.LineRec) : Result StateD :=
  let L := stateLk st in
  match r with
  | LRName i r => n <- nameOf L r ;; fresh Names (st_names st) i ;;_
      inr (mkStateD ((i,n)::st_names st) (st_levels st) (st_exprs st) (st_decls st))
  | LRLevel i r => fresh Levels (st_levels st) i ;;_ u <- levelOf L r ;;
      inr (mkStateD (st_names st) ((i,u)::st_levels st) (st_exprs st) (st_decls st))
  | LRExpr i r => fresh Expressions (st_exprs st) i ;;_ e <- exprOf L r ;;
      inr (mkStateD (st_names st) (st_levels st) ((i,e)::st_exprs st) (st_decls st))
  | LRDecl d => d' <- declOf L d ;;
      inr (mkStateD (st_names st) (st_levels st) (st_exprs st) (st_decls st++[d']))
  | LRHeader | LRBlank => inr st end.
Fixpoint parseLines (st : StateD) (lines : list Bytes) : Result StateD :=
  match lines with [] => inr st | line::rest =>
    match Scan.scanRecord line with
    | err tag suffix => inl (ScanFailure tag suffix)
    | ok r _ => st' <- applyLine st r ;; parseLines st' rest end end.
Definition parseBytes bs := parseLines StateD_init (splitLines bs).
Definition parseChunks chunks := parseBytes (concatBytes chunks).

(** Successful reconstruction never changes a previously resolved index.
    The declaration component is a prefix extension, so order is preserved. *)
Definition Extends (st st' : StateD) : Prop :=
  (forall i n, table_get (st_names st) i = Some n -> table_get (st_names st') i = Some n) /\
  (forall i u, table_get (st_levels st) i = Some u -> table_get (st_levels st') i = Some u) /\
  (forall i e, table_get (st_exprs st) i = Some e -> table_get (st_exprs st') i = Some e) /\
  exists added, st_decls st' = st_decls st ++ added.
Theorem Extends_refl : forall st, Extends st st.
Proof. intro st; repeat split; auto. exists []; rewrite app_nil_r; reflexivity. Qed.
Theorem Extends_trans : forall a b c, Extends a b -> Extends b c -> Extends a c.
Proof.
  intros a b c [Hn [Hl [He [xs Hds]]]] [Hn' [Hl' [He' [ys Hds']]]].
  repeat split; eauto. exists (xs++ys). rewrite Hds',Hds,app_assoc; reflexivity.
Qed.
Theorem applyLine_extends : forall st r st', applyLine st r = inr st' -> Extends st st'.
Proof.
  intros st r st' H; destruct r as [i nr|i lr|i er|dr| |].
  - cbn [applyLine] in H.
    destruct (nameOf (stateLk st) nr) as [failure|n] eqn:E; cbn [bind] in H; [discriminate|].
    unfold fresh in H. destruct (table_bound (st_names st) i) eqn:Hfresh; cbn [bind] in H; [discriminate|].
    inversion H; subst. unfold Extends; cbn. repeat split; auto.
    + intros; eapply table_get_insert_keep; eassumption.
    + exists []; rewrite app_nil_r; reflexivity.
  - cbn [applyLine] in H. unfold fresh in H.
    destruct (table_bound (st_levels st) i) eqn:Hfresh; cbn [bind] in H; [discriminate|].
    destruct (levelOf (stateLk st) lr) as [failure|u] eqn:E; cbn [bind] in H; [discriminate|].
    inversion H; subst. unfold Extends; cbn. repeat split; auto.
    + intros; eapply table_get_insert_keep; eassumption.
    + exists []; rewrite app_nil_r; reflexivity.
  - cbn [applyLine] in H. unfold fresh in H.
    destruct (table_bound (st_exprs st) i) eqn:Hfresh; cbn [bind] in H; [discriminate|].
    destruct (exprOf (stateLk st) er) as [failure|e] eqn:E; cbn [bind] in H; [discriminate|].
    inversion H; subst. unfold Extends; cbn. repeat split; auto.
    + intros; eapply table_get_insert_keep; eassumption.
    + exists []; rewrite app_nil_r; reflexivity.
  - cbn [applyLine] in H.
    destruct (declOf (stateLk st) dr) as [failure|d] eqn:E; cbn [bind] in H; [discriminate|].
    inversion H; subst. unfold Extends; cbn. repeat split; auto. exists [d]; reflexivity.
  - inversion H; subst; apply Extends_refl.
  - inversion H; subst; apply Extends_refl.
Qed.
Theorem parseLines_extends : forall lines st st', parseLines st lines = inr st' -> Extends st st'.
Proof.
  induction lines as [|l ls IH]; intros st st' H; cbn [parseLines] in H.
  - inversion H; apply Extends_refl.
  - destruct (Scan.scanRecord l) as [r rest|tag rest]; [|discriminate].
    destruct (applyLine st r) as [err|st1] eqn:E; cbn [bind] in H; [discriminate|].
    eapply Extends_trans; [eapply applyLine_extends; eauto|eapply IH; eauto].
Qed.
Theorem applyLine_keeps : forall st r st', applyLine st r = inr st' -> Keeps st st'.
Proof.
  intros st r st' H. apply applyLine_extends in H as [Hn [Hl [He [xs Hd]]]].
  unfold Keeps; repeat split; auto. intros d Hin. rewrite Hd; apply in_or_app; left; exact Hin.
Qed.
Theorem parseLines_app : forall before after st,
  parseLines st (before++after) = bind (parseLines st before) (fun mid => parseLines mid after).
Proof.
  induction before as [|l ls IH]; intros after st; cbn [List.app parseLines bind]; [reflexivity|].
  destruct (Scan.scanRecord l) as [r rest|tag rest]; [|reflexivity].
  destruct (applyLine st r); cbn [bind]; [reflexivity|apply IH].
Qed.
Theorem parseLines_record : forall before line after st final r mid d,
  parseLines st before = inr mid -> Scan.scanRecord line = ok (LRDecl r) [] ->
  declOf (stateLk mid) r = inr d -> parseLines st (before++line::after) = inr final ->
  In d (st_decls final).
Proof.
  intros before line after st final r mid d Hbefore Hscan Hdecl Hfinal.
  rewrite parseLines_app,Hbefore in Hfinal. cbn [bind parseLines] in Hfinal.
  rewrite Hscan in Hfinal. cbn [applyLine] in Hfinal. rewrite Hdecl in Hfinal.
  cbn [bind] in Hfinal. apply parseLines_extends in Hfinal as [_ [_ [_ [xs Hd]]]].
  rewrite Hd. apply in_or_app; left. cbn. apply in_or_app; right. left; reflexivity.
Qed.
Theorem const_lookup_resolves_all_levels : forall L n us e,
  exprOf L (ERConst n us) = inr e -> exists nm ls,
    name L n = inr nm /\ mapM (level L) us = inr ls /\ e = EConst nm ls.
Proof.
  intros L n us e H; cbn [exprOf] in H.
  destruct (name L n) as [err|nm] eqn:En; cbn [bind] in H; [discriminate|].
  destruct (mapM (level L) us) as [err|ls] eqn:El; cbn [bind] in H; [discriminate|].
  inversion H; subst. eauto.
Qed.
Theorem cv_lookup_preserves_parameters : forall L r cv,
  cvOf L r = inr cv -> mapM (name L) (cvLevelParams r) = inr (cv_lparams cv).
Proof.
  intros L r cv H; unfold cvOf in H.
  destruct (name L (cvName r)); cbn [bind] in H; [discriminate|].
  destruct (expr L (cvType r)); cbn [bind] in H; [discriminate|].
  destruct (mapM (name L) (cvLevelParams r)) eqn:E; cbn [bind] in H; [discriminate|].
  inversion H; subst; reflexivity.
Qed.
Theorem mapM_length : forall A B (f : A -> Result B) xs ys,
  mapM f xs = inr ys -> List.length xs = List.length ys.
Proof.
  intros A B f xs; induction xs as [|x xs IH]; intros ys H; cbn [mapM] in H.
  - inversion H; reflexivity.
  - destruct (f x); cbn [bind] in H; [discriminate|].
    destruct (mapM f xs) eqn:E; cbn [bind] in H; [discriminate|].
    inversion H; subst; cbn; f_equal; eapply IH; eauto.
Qed.

Theorem parseLines_app_inv : forall before after st final,
  parseLines st (before++after) = inr final -> exists mid,
  parseLines st before = inr mid /\ parseLines mid after = inr final.
Proof.
  intros before after st final H; rewrite parseLines_app in H.
  destruct (parseLines st before) as [err|mid] eqn:E; cbn [bind] in H; [discriminate|].
  exists mid; auto.
Qed.
Theorem parseLines_cons_inv : forall line rest st final r,
  Scan.scanRecord line = ok r [] -> parseLines st (line::rest) = inr final ->
  exists mid, applyLine st r = inr mid /\ parseLines mid rest = inr final.
Proof.
  intros line rest st final r E H; cbn [parseLines] in H; rewrite E in H.
  destruct (applyLine st r) as [err|mid] eqn:Em; cbn [bind] in H; [discriminate|].
  exists mid; auto.
Qed.
Theorem applyLine_nameFalse : forall st st' i,
  table_get (st_names st) 0 = Some NAnon ->
  applyLine st (LRName i (NRStr 0 (bytes "False"))) = inr st' ->
  table_get (st_names st') i = Some falseName.
Proof.
  intros st st' i H0 H. unfold applyLine, nameOf, stateLk in H. cbn [name] in H. unfold lookup in H.
  rewrite H0 in H. cbn [bind] in H. unfold fresh in H.
  destruct (table_bound (st_names st) i); [discriminate|]. cbn [bind] in H.
  inversion H; subst; apply table_get_insert_same.
Qed.
Theorem applyLine_constFalse : forall st st' i j,
  table_get (st_names st) i = Some falseName ->
  applyLine st (LRExpr j (ERConst i [])) = inr st' ->
  table_get (st_exprs st') j = Some (EConst falseName []).
Proof.
  intros st st' i j Hi H. cbn [applyLine] in H. unfold fresh in H.
  destruct (table_bound (st_exprs st) j); [discriminate|].
  cbn [bind] in H. unfold exprOf, stateLk in H. cbn [name] in H. unfold lookup in H. rewrite Hi in H.
  cbn [bind mapM] in H. inversion H; subst; apply table_get_insert_same.
Qed.
Theorem applyLine_thmFalse : forall st st' k j v,
  table_get (st_exprs st) j = Some (EConst falseName []) ->
  applyLine st (LRDecl (DRThm (mkCVRec k [] j) v)) = inr st' ->
  exists n vl, In (DeclThm (mkConstantVal n [] (EConst falseName [])) vl) (st_decls st').
Proof.
  intros st st' k j v Hj H. unfold applyLine, declOf, cvOf, stateLk in H. cbn [cvName cvType cvLevelParams name expr] in H. unfold lookup in H.
  destruct (table_get (st_names st) k); cbn [bind] in H; [|discriminate].
  rewrite Hj in H. cbn [bind mapM] in H.
  destruct (table_get (st_exprs st) v); cbn [bind] in H; [|discriminate].
  inversion H; subst. exists n,e. cbn. apply in_or_app; right; left; reflexivity.
Qed.
(** Byte-level recognition condition, using the complete grammar: arbitrary
    valid records may occur between the three significant records. *)
Definition HasFalseRecords (lines : list Bytes) : Prop :=
  exists pre middle tail after nameLine constLine thmLine i j k v,
    lines = pre ++ nameLine :: (middle ++ constLine :: (tail ++ thmLine :: after)) /\
    Scan.scanRecord nameLine = ok (LRName i (NRStr 0 (bytes "False"))) [] /\
    Scan.scanRecord constLine = ok (LRExpr j (ERConst i [])) [] /\
    Scan.scanRecord thmLine = ok (LRDecl (DRThm (mkCVRec k [] j) v)) [].
Theorem parseLines_hasFalse : forall lines st,
  HasFalseRecords lines -> parseLines StateD_init lines = inr st ->
  exists n v, In (DeclThm (mkConstantVal n [] (EConst falseName [])) v) (st_decls st).
Proof.
  intros lines final Hfalse H.
  destruct Hfalse as (pre & middle & tail & after & nl & el & tl & i & j & k & v & Heq & Hn & He & Ht).
  subst lines.
  apply parseLines_app_inv in H as [s0 [Hp H]].
  apply (@parseLines_cons_inv nl _ s0 final _ Hn) in H as [s1 [Hname H]].
  assert (H0 : table_get (st_names s0) 0 = Some NAnon).
  { apply parseLines_extends in Hp as [Hp _]. apply Hp. reflexivity. }
  pose proof (@applyLine_nameFalse s0 s1 i H0 Hname) as Hi.
  apply parseLines_app_inv in H as [s2 [Hm H]].
  apply (@parseLines_cons_inv el _ s2 final _ He) in H as [s3 [Hconst H]].
  apply parseLines_extends in Hm as [Hnm _].
  pose proof (@applyLine_constFalse s2 s3 i j (Hnm _ _ Hi) Hconst) as Hj.
  apply parseLines_app_inv in H as [s4 [Htail H]].
  apply (@parseLines_cons_inv tl _ s4 final _ Ht) in H as [s5 [Hthm H]].
  apply parseLines_extends in Htail as [_ [_ [Hex _]]].
  destruct (@applyLine_thmFalse s4 s5 k j v (Hex _ _ Hj) Hthm) as [n [vl HIn]].
  apply parseLines_extends in H as [_ [_ [_ [added Hds]]]].
  exists n,vl. rewrite Hds; apply in_or_app; left; exact HIn.
Qed.
Definition ChunksHaveFalseRecords chunks := HasFalseRecords (splitLines (concatBytes chunks)).
Theorem parseChunks_hasFalse : forall chunks st,
  ChunksHaveFalseRecords chunks -> parseChunks chunks = inr st ->
  exists n v, In (DeclThm (mkConstantVal n [] (EConst falseName [])) v) (st_decls st).
Proof. intros; eapply parseLines_hasFalse; eauto. Qed.

End ExportC.
