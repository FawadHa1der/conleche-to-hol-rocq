(** Actual generated-recursor class selection and major diagnostics.
    Universe uncertainty remains a false class match where the source does;
    the outside-major universe check retains its explicit resource decline. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat.
From ConLeche Require Import Syntax LevelCompare BlockParts BlockInstall BlockPositivity BlockRecursor BlockRecCheck
 SourceIndex CachedBlockRecCheck SourceDiagnosticState SourceDiagnosticBlockOps SourceDiagnosticRecData SourceDiagnosticValues ScanTypes.
Import ListNotations BlockInstallation BlockPositivity BlockRecursors GeneratedRecursorCheck SourceDiagnosticBlockOps.
Unset Implicit Arguments.
Module SourceDiagnosticRecTargets.
Module S:=SourceDiagnosticState.
Module O:=SourceDiagnosticBlockOps.
Module D:=SourceDiagnosticRecData.
Module K:=CachedBlockRecCheck.
Module B:=InductiveBlocks.
Definition text:=ScanTypes.bytes.
Local Open Scope diagnostic_block_scope.
Definition classKeyOf np params k:=S.lift(D.classKeyOf np params k).
Fixpoint resultMapM {A D} (f : A -> S.CheckCM D) xs : S.CheckCM (list D) :=
  match xs with [] => ret [] | x::xs => y <- f x ;; ys <- resultMapM f xs ;; ret (y::ys) end.
Fixpoint targetParamsDefEq ops env d absM pfvs xs ys : S.CheckCM bool :=
  match xs,ys with [],[] => ret true | a::xs,b::ys =>
    if (bvarBound a =? 0) && (bvarBound b =? 0) && (fvarRange a <=? List.length pfvs) && (fvarRange b <=? List.length pfvs) then
      let a' := absM (targetCanonParams pfvs a) in let b' := absM (targetCanonParams pfvs b) in
      if exprEq a' b' then targetParamsDefEq ops env d absM pfvs xs ys
      else opInfer ops env d a' ;; opInfer ops env d b' ;;
        ok <- opDefEq ops env d a' b' ;;
        if ok then targetParamsDefEq ops env d absM pfvs xs ys else ret false
    else ret false | _,_ => ret false end.
Definition targetClassMatch ops env p formerTys pfvs us ds lvls eds : S.CheckCM bool :=
  match UniverseCompare.isEquivList us lvls with Some true =>
    targetParamsDefEq ops env (List.length pfvs+List.length formerTys)
      (targetAbs (B.memberNames p) (map LParam (B.blockLps p)) (targetHoles formerTys (List.length pfvs))) pfvs ds eds
  | _ => ret false end.
Fixpoint targetMajorNfs ops env p formerTys pfvs us ds (ctors : list (ConstantVal*nat)) es : S.CheckCM (list NestCtorNf) :=
  match es with [] => ret [] | e::es =>
    rest <- targetMajorNfs ops env p formerTys pfvs us ds ctors es ;;
    if existsb (fun c => Name_eqb (cv_name (fst c)) (nfCtor e)) ctors then
      ok <- targetClassMatch ops env p formerTys pfvs us ds (nfLevels e) (nfArgs e) ;;
      ret (if ok then e::rest else rest)
    else ret rest end.
Definition targetCtorsOf env i := nestContainer (mkNestCtx [] [] 0 [] [] LZero (SourceIndex.find env)) i.
Definition targetOutsideInst env i us ds : S.CheckCM (nat*Level) :=
  match SourceIndex.find env i with Some (CIInd cv _) =>
    ty <- unwrap Invalid ContainerParameters(text("target rec: the major's type former does not bind its parameters (official: ill-formed inductive type)"%string)) (instPisWith ds (instantiateLevels (cv_lparams cv) us (cv_type cv))) ;;
    match B.piBinders ty with (bs,ESort s) => ret (List.length bs,s) | _ => fail Invalid ContainerSort(text("target rec: the major's type former is not a telescope ending in a sort (official: type expected)"%string)) end
  | _ => fail Invalid MissingContainer(text("target rec: the recursor's major is not a stored inductive"%string)) end.
Definition targetMajorOf env p ctors pfvs fvs mty : S.CheckCM TargetMajor :=
  let args := getAppArgs mty in
  match getAppFn mty with EConst i us =>
    match B.findNameIdx (B.memberNames p) i with
    | Some t =>
      ms <- unwrap Internal MissingHole(text("target rec: member"%string)) (nth_error (B.bs_members p) t) ;;
      cs <- unwrap Internal CtorTelescope(text("target rec: member constructors"%string)) (nth_error ctors t) ;;
      guard (B.levelListEq us (map LParam (B.blockLps p)) && exprListEq (firstn (B.bs_nP p) args) (firstn (B.bs_nP p) fvs)) Invalid ParameterMismatch(text("target rec: the recursor's major premise is not the member at its parameters and its index binders"%string)) ;;
      ret (mkTargetMajor i us (firstn (B.bs_nP p) fvs) (B.bs_nP p) (B.ms_nIdx ms) cs (Some t) [] pfvs)
    | None =>
      guard (negb (Name_eqb i quotName)) Invalid NonValidOccurrence(text("target rec: the recursor's major is Quot, which is no inductive"%string)) ;;
      q <- unwrap Invalid MissingContainer(text("target rec: the recursor's major is not a stored inductive"%string)) (targetCtorsOf env i) ;;
      let ds := firstn (fst q) args in
      guard ((List.length ds =? fst q) && forallb (fun x => (bvarBound x =? 0) && (fvarRange x <=? B.bs_nP p)) ds) Invalid ContainerLocalVariable(text("target rec: the major's parameters mention more than the recursor's parameters"%string)) ;;
      guard (existsb (nestOcc (B.memberNames p) 0 0) ds) Invalid NonValidOccurrence(text("target rec: the recursor's major is an outside inductive at an instantiation that is no auxiliary type of the block (official generates no such auxiliary recursor: `elim_nested_inductive`, `is_nested`)"%string)) ;;
      r <- targetOutsideInst env i us ds ;;
      ok <- liftFueled UniverseMismatch (UniverseCompare.isEquiv (snd r) (B.bs_resSort p)) ;;
      guard ok Invalid UniverseMismatch(text("target rec: the recursor's major lives in another universe than the block (Q1)"%string)) ;;
      ret (mkTargetMajor i us ds (fst q) (fst r) (snd q) None [] pfvs) end
  | _ => fail Invalid MissingContainer(text("target rec: the recursor's major is not a stored inductive"%string)) end.
Fixpoint targetPinTys ops env d xs : S.CheckCM unit := match xs with [] => ret tt | x::xs =>
  opInfer ops env d x ;; targetPinTys ops env d xs end.
Definition targetMajorPins ops env rp m : S.CheckCM unit :=
  match majorMember m with Some _ => ret tt | None =>
    targetPinTys ops env rp (majorArgs m) ;;
    opInfer ops env rp (mkAppN (EConst (majorInd m) (majorLevels m)) (majorArgs m)) ;; ret tt end.
Definition targetK53 ops env p formerTys mc tele majDom f : S.CheckCM bool :=
  match B.stripPis (List.length tele) f with None => ret false | Some (teleW,leafW) =>
    if negb (exprListEq (map eraseFVarTys teleW) (map eraseFVarTys tele)) then ret false
    else match getAppFn leafW,getAppFn majDom with EConst i' us',EConst i _ =>
      if Name_eqb i' i && (List.length (getAppArgs leafW) =? List.length (getAppArgs majDom)) &&
        exprListEq (map eraseFVarTys (skipn (majorNumParams mc) (getAppArgs leafW)))
          (map eraseFVarTys (skipn (majorNumParams mc) (getAppArgs majDom))) &&
        nestOcc (B.memberNames p) 0 0 (mkAppN (EConst i' us') (firstn (majorNumParams mc) (getAppArgs leafW))) then
        targetClassMatch ops env p formerTys (majorOpeners mc) (majorLevels mc) (majorArgs mc) us'
          (firstn (majorNumParams mc) (getAppArgs leafW))
      else ret false | _,_ => ret false end end.
Fixpoint classMajors ops env p ctors pfvs keys : S.CheckCM (list TargetMajor) :=
  match keys with [] => ret [] | key::keys =>
    m <- targetMajorOf env p ctors pfvs pfvs (mkAppN (EConst (classInd key) (classLevels key)) (classArgs key)) ;;
    targetMajorPins ops env (B.bs_nP p) m ;;
    ms <- classMajors ops env p ctors pfvs keys ;; ret (m::ms) end.
Fixpoint classesNfs ops env p formerTys tbl ms : S.CheckCM (list TargetMajor) :=
  match ms with [] => ret [] | m::ms =>
    es <- targetMajorNfs ops env p formerTys (majorOpeners m) (majorLevels m) (majorArgs m) (majorCtors m) tbl ;;
    rest <- classesNfs ops env p formerTys tbl ms ;; ret (majorWithNfs m es::rest) end.
Definition classNPcOf p env i := if Name_mem i (B.memberNames p) then B.bs_nP p
  else match SourceIndex.find env i with Some (CIInd _ caps) => caps_nparams caps | _ => 0 end.
Definition checkBlockClasses ops env p params ctors : S.CheckCM (ClassRead*list TargetMajor) :=
  rd <- unwrap Invalid FormerTelescope(text("generated recursor: the recursor family is not of the generated shape (official: invalid recursor)"%string)) (classRead (B.bs_nP p) (classNPcOf p env) (B.bs_recs p)) ;;
  keys <- resultMapM (classKeyOf (B.bs_nP p) params) (classes rd) ;;
  ms <- classMajors ops env p ctors params keys ;;
  guard (forallb (fun t => List.length (filter (fun m => B.optionNatEq (majorMember m) (Some t)) ms) =? 1) (seq 0 (B.blockK p))) Invalid NonValidOccurrence(text("generated recursor: the recursor family does not have exactly one class per member (official: invalid recursor)"%string)) ;;
  ret (rd,ms).

Lemma key_refines np params k:S.Refines(classKeyOf np params k)(K.classKeyOf np params k).
Proof. apply SourceDiagnosticValues.lift_same,D.key_erasure. Qed.
Ltac step:=apply S.bind_refines;[|intro].
Theorem maps:forall A T(f:A->S.CheckCM T)(g:A->CachedState.CachedState.CheckCM T),
 (forall a,S.Refines(f a)(g a))->forall xs,S.Refines(resultMapM f xs)(K.resultMapM g xs).
Proof. intros A T f g Same xs;induction xs;cbn[resultMapM K.resultMapM];[apply O.ret_refines|];step;[apply Same|];step;[exact IHxs|apply O.ret_refines]. Qed.
Theorem outside:forall env i us ds,S.Refines(targetOutsideInst env i us ds)(K.targetOutsideInst env i us ds).
Proof.
 intros;unfold targetOutsideInst,K.targetOutsideInst;destruct(SourceIndex.find env i)as[ci|];[destruct ci|];try apply O.fail_refines.
 step;[apply O.unwrap_refines|];destruct(B.piBinders a)as[bs body];destruct body;try apply O.fail_refines;apply O.ret_refines.
Qed.
Theorem major:forall env p ctors pfvs fvs mty,
 S.Refines(targetMajorOf env p ctors pfvs fvs mty)(K.targetMajorOf env p ctors pfvs fvs mty).
Proof.
 intros;unfold targetMajorOf,K.targetMajorOf;destruct(getAppFn mty);try apply O.fail_refines.
 destruct(B.findNameIdx _ _).
 - step;[apply O.unwrap_refines|];step;[apply O.unwrap_refines|];step;[apply O.guard_refines|apply O.ret_refines].
 - step;[apply O.guard_refines|];step;[apply O.unwrap_refines|];step;[apply O.guard_refines|];step;[apply O.guard_refines|].
   step;[apply outside|];step;[apply O.fueled_refines|];step;[apply O.guard_refines|apply O.ret_refines].
Qed.
Section Correspondence.
Variables(r:O.Ops)(q:CachedBlockOps.CachedBlockOps.Ops).
Hypothesis Same:O.Related r q.
Theorem params:forall env d absM pfvs xs ys,
 S.Refines(targetParamsDefEq r env d absM pfvs xs ys)(K.targetParamsDefEq q env d absM pfvs xs ys).
Proof.
 intros env d absM pfvs xs;induction xs as[|x xs IH];intros[|y ys];cbn[targetParamsDefEq K.targetParamsDefEq];try apply O.ret_refines.
 destruct(andb _ _);[|apply O.ret_refines];destruct(exprEq _ _);[apply IH|].
 step;[apply(O.related_infer r q Same)|];step;[apply(O.related_infer r q Same)|];apply S.bind_refines;[apply(O.related_defeq r q Same)|intros[];[apply IH|apply O.ret_refines]].
Qed.
Theorem class_match:forall env p tys pfvs us ds vs es,
 S.Refines(targetClassMatch r env p tys pfvs us ds vs es)(K.targetClassMatch q env p tys pfvs us ds vs es).
Proof. intros;unfold targetClassMatch,K.targetClassMatch;destruct(UniverseCompare.isEquivList us vs)as[[]|];try apply O.ret_refines;apply params. Qed.
Theorem normals:forall env p tys pfvs us ds ctors es,
 S.Refines(targetMajorNfs r env p tys pfvs us ds ctors es)(K.targetMajorNfs q env p tys pfvs us ds ctors es).
Proof.
 intros env p tys pfvs us ds ctors es;induction es;cbn[targetMajorNfs K.targetMajorNfs];[apply O.ret_refines|].
 step;[exact IHes|];destruct(existsb _ _);[step;[apply class_match|apply O.ret_refines]|apply O.ret_refines].
Qed.
Theorem pin_types:forall env d xs,S.Refines(targetPinTys r env d xs)(K.targetPinTys q env d xs).
Proof. intros env d xs;induction xs;cbn[targetPinTys K.targetPinTys];[apply O.ret_refines|];step;[apply(O.related_infer r q Same)|exact IHxs]. Qed.
Theorem pins:forall env rp m,S.Refines(targetMajorPins r env rp m)(K.targetMajorPins q env rp m).
Proof.
 intros;unfold targetMajorPins,K.targetMajorPins;destruct(majorMember m);[apply O.ret_refines|].
 step;[apply pin_types|];step;[apply(O.related_infer r q Same)|apply O.ret_refines].
Qed.
Theorem majors:forall env p ctors pfvs keys,S.Refines(classMajors r env p ctors pfvs keys)(K.classMajors q env p ctors pfvs keys).
Proof.
 intros env p ctors pfvs keys;induction keys;cbn[classMajors K.classMajors];[apply O.ret_refines|].
 step;[apply major|];step;[apply pins|];step;[exact IHkeys|apply O.ret_refines].
Qed.
Theorem class_normals:forall env p tys tbl ms,S.Refines(classesNfs r env p tys tbl ms)(K.classesNfs q env p tys tbl ms).
Proof.
 intros env p tys tbl ms;induction ms;cbn[classesNfs K.classesNfs];[apply O.ret_refines|].
 step;[apply normals|];step;[exact IHms|apply O.ret_refines].
Qed.
Theorem classes:forall env p ps ctors,S.Refines(checkBlockClasses r env p ps ctors)(K.checkBlockClasses q env p ps ctors).
Proof.
 intros;unfold checkBlockClasses,K.checkBlockClasses.
 step;[apply O.unwrap_refines|];step;[apply maps;intro;apply key_refines|];step;[apply majors|];step;[apply O.guard_refines|apply O.ret_refines].
Qed.
Theorem k53 env p tys mc tele majDom f:S.Refines(targetK53 r env p tys mc tele majDom f)(K.targetK53 q env p tys mc tele majDom f).
Proof.
 unfold targetK53,K.targetK53;destruct(B.stripPis(List.length tele)f)as[[teleW leafW]|];[|apply O.ret_refines].
 destruct(negb _);[apply O.ret_refines|].
 destruct(getAppFn leafW),(getAppFn majDom);try apply O.ret_refines.
 destruct(andb _ _);[apply class_match|apply O.ret_refines].
Qed.
End Correspondence.
End SourceDiagnosticRecTargets.
Print Assumptions SourceDiagnosticRecTargets.classes.
Print Assumptions SourceDiagnosticRecTargets.k53.
