(** Deferred generated-recursor target selection. Outside majors
    retain actual container lookup, occurrence and universe guards;
    class reading is the explicit source motive-slot query program. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat.
From ConLeche Require Import Syntax LevelCompare BlockParts BlockInstall BlockPositivity BlockRecursor BlockRecCheck
 SourceIndex SourceDiagnosticState SourceDiagnosticBlockOps SourceDiagnosticRecData SourceDiagnosticRecTargets
 SourcePromiseState SourcePromiseBlockOps SourcePromiseBlockContext SourcePromiseContainerQueries
 SourcePromiseBlockData SourcePromiseClassRead SourcePromisePositivity ScanTypes.
Import ListNotations BlockInstallation BlockPositivity BlockRecursors GeneratedRecursorCheck SourcePromiseBlockOps.
Unset Implicit Arguments.
Module SourcePromiseRecTargets.
Module S:=SourcePromiseState.
Module D:=SourceDiagnosticRecData.
Module B:=InductiveBlocks.
Module N:=SourcePromiseContainerQueries.
Module BD:=SourcePromiseBlockData.
Module CR:=SourcePromiseClassRead.
Definition text:=ScanTypes.bytes.
Local Open Scope promise_block_scope.
Definition classKeyOf np params k:=S.lift(D.classKeyOf np params k).
Fixpoint resultMapM {A D} (f : A -> S.CheckCM D) xs : S.CheckCM (list D) :=
  match xs with [] => ret [] | x::xs => y <- f x ;; ys <- resultMapM f xs ;; ret (y::ys) end.
Fixpoint targetParamsDefEq ops d absM pfvs xs ys : S.CheckCM bool :=
  match xs,ys with [],[] => ret true | a::xs,b::ys =>
    if (bvarBound a =? 0) && (bvarBound b =? 0) && (fvarRange a <=? List.length pfvs) && (fvarRange b <=? List.length pfvs) then
      let a' := absM (targetCanonParams pfvs a) in let b' := absM (targetCanonParams pfvs b) in
      if exprEq a' b' then targetParamsDefEq ops d absM pfvs xs ys
      else opInfer ops d a' ;; opInfer ops d b' ;;
        ok <- opDefEq ops d a' b' ;;
        if ok then targetParamsDefEq ops d absM pfvs xs ys else ret false
    else ret false | _,_ => ret false end.
Definition targetClassMatch ops p formerTys pfvs us ds lvls eds : S.CheckCM bool :=
  match UniverseCompare.isEquivList us lvls with Some true =>
    targetParamsDefEq ops (List.length pfvs+List.length formerTys)
      (targetAbs (B.memberNames p) (map LParam (B.blockLps p)) (targetHoles formerTys (List.length pfvs))) pfvs ds eds
  | _ => ret false end.
Fixpoint targetMajorNfs ops p formerTys pfvs us ds (ctors : list (ConstantVal*nat)) es : S.CheckCM (list NestCtorNf) :=
  match es with [] => ret [] | e::es =>
    rest <- targetMajorNfs ops p formerTys pfvs us ds ctors es ;;
    if existsb (fun c => Name_eqb (cv_name (fst c)) (nfCtor e)) ctors then
      ok <- targetClassMatch ops p formerTys pfvs us ds (nfLevels e) (nfArgs e) ;;
      ret (if ok then e::rest else rest)
    else ret rest end.
Definition outsideBody(found:option ConstantInfo)us ds:SourceDiagnosticState.CheckCM(nat*Level):=
 match found with Some(CIInd cv _)=>SourceDiagnosticState.bind
 (SourceDiagnosticBlockOps.unwrap Invalid ContainerParameters(text("target rec: the major's type former does not bind its parameters (official: ill-formed inductive type)"%string))
 (instPisWith ds(instantiateLevels(cv_lparams cv)us(cv_type cv))))(fun ty=>
 match B.piBinders ty with(bs,ESort s)=>SourceDiagnosticBlockOps.ret(List.length bs,s)
 |_=>SourceDiagnosticBlockOps.fail Invalid ContainerSort(text("target rec: the major's type former is not a telescope ending in a sort (official: type expected)"%string))end)
 |_=>SourceDiagnosticBlockOps.fail Invalid MissingContainer(text("target rec: the recursor's major is not a stored inductive"%string))end.
Definition targetOutsideInst i us ds:=S.bind(S.constant i)(fun found=>S.pure(outsideBody found us ds)).
Definition targetMajorOf p ctors pfvs fvs mty : S.CheckCM TargetMajor :=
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
      q <- S.query(BD.unwrap Invalid MissingContainer(text("target rec: the recursor's major is not a stored inductive"%string))(N.container i)) ;;
      let ds := firstn (fst q) args in
      guard ((List.length ds =? fst q) && forallb (fun x => (bvarBound x =? 0) && (fvarRange x <=? B.bs_nP p)) ds) Invalid ContainerLocalVariable(text("target rec: the major's parameters mention more than the recursor's parameters"%string)) ;;
      guard (existsb (nestOcc (B.memberNames p) 0 0) ds) Invalid NonValidOccurrence(text("target rec: the recursor's major is an outside inductive at an instantiation that is no auxiliary type of the block (official generates no such auxiliary recursor: `elim_nested_inductive`, `is_nested`)"%string)) ;;
      r <- targetOutsideInst i us ds ;;
      ok <- liftFueled UniverseMismatch (UniverseCompare.isEquiv (snd r) (B.bs_resSort p)) ;;
      guard ok Invalid UniverseMismatch(text("target rec: the recursor's major lives in another universe than the block (Q1)"%string)) ;;
      ret (mkTargetMajor i us ds (fst q) (fst r) (snd q) None [] pfvs) end
  | _ => fail Invalid MissingContainer(text("target rec: the recursor's major is not a stored inductive"%string)) end.
Fixpoint targetPinTys ops d xs : S.CheckCM unit := match xs with [] => ret tt | x::xs =>
  opInfer ops d x ;; targetPinTys ops d xs end.
Definition targetMajorPins ops rp m : S.CheckCM unit :=
  match majorMember m with Some _ => ret tt | None =>
    targetPinTys ops rp (majorArgs m) ;;
    opInfer ops rp (mkAppN (EConst (majorInd m) (majorLevels m)) (majorArgs m)) ;; ret tt end.
Definition targetK53 ops p formerTys mc tele majDom f : S.CheckCM bool :=
  match B.stripPis (List.length tele) f with None => ret false | Some (teleW,leafW) =>
    if negb (exprListEq (map eraseFVarTys teleW) (map eraseFVarTys tele)) then ret false
    else match getAppFn leafW,getAppFn majDom with EConst i' us',EConst i _ =>
      if Name_eqb i' i && (List.length (getAppArgs leafW) =? List.length (getAppArgs majDom)) &&
        exprListEq (map eraseFVarTys (skipn (majorNumParams mc) (getAppArgs leafW)))
          (map eraseFVarTys (skipn (majorNumParams mc) (getAppArgs majDom))) &&
        nestOcc (B.memberNames p) 0 0 (mkAppN (EConst i' us') (firstn (majorNumParams mc) (getAppArgs leafW))) then
        targetClassMatch ops p formerTys (majorOpeners mc) (majorLevels mc) (majorArgs mc) us'
          (firstn (majorNumParams mc) (getAppArgs leafW))
      else ret false | _,_ => ret false end end.
Fixpoint classMajors ops p ctors pfvs keys : S.CheckCM (list TargetMajor) :=
  match keys with [] => ret [] | key::keys =>
    m <- targetMajorOf p ctors pfvs pfvs (mkAppN (EConst (classInd key) (classLevels key)) (classArgs key)) ;;
    targetMajorPins ops (B.bs_nP p) m ;;
    ms <- classMajors ops p ctors pfvs keys ;; ret (m::ms) end.
Fixpoint classesNfs ops p formerTys tbl ms : S.CheckCM (list TargetMajor) :=
  match ms with [] => ret [] | m::ms =>
    es <- targetMajorNfs ops p formerTys (majorOpeners m) (majorLevels m) (majorArgs m) (majorCtors m) tbl ;;
    rest <- classesNfs ops p formerTys tbl ms ;; ret (majorWithNfs m es::rest) end.
Definition checkBlockClasses ops p params ctors : S.CheckCM (ClassRead*list TargetMajor) :=
  rd <- S.query(BD.unwrap Invalid FormerTelescope(text("generated recursor: the recursor family is not of the generated shape (official: invalid recursor)"%string))(CR.read(B.bs_nP p)(CR.parameterCount p)(B.bs_recs p))) ;;
  keys <- resultMapM (classKeyOf (B.bs_nP p) params) (classes rd) ;;
  ms <- classMajors ops p ctors params keys ;;
  guard (forallb (fun t => List.length (filter (fun m => B.optionNatEq (majorMember m) (Some t)) ms) =? 1) (seq 0 (B.blockK p))) Invalid NonValidOccurrence(text("generated recursor: the recursor family does not have exactly one class per member (official: invalid recursor)"%string)) ;;
  ret (rd,ms).

Section Correspondence.
Variable fe:SourceIndex.Indexed.
Lemma key_same np params k:S.Same fe(classKeyOf np params k)(SourceDiagnosticRecTargets.classKeyOf np params k).
Proof. apply S.lift_same. Qed.
Ltac step:=apply S.bind_same;[|intro].
Theorem maps:forall A T(f:A->S.CheckCM T)(g:A->SourceDiagnosticState.CheckCM T),
 (forall a,S.Same fe(f a)(g a))->forall xs,S.Same fe(resultMapM f xs)(SourceDiagnosticRecTargets.resultMapM g xs).
Proof. intros A T f g Same xs;induction xs;cbn[resultMapM SourceDiagnosticRecTargets.resultMapM];[apply SourcePromiseBlockOps.ret_same|];step;[apply Same|];step;[exact IHxs|apply SourcePromiseBlockOps.ret_same]. Qed.
Theorem outside i us ds:S.Same fe(targetOutsideInst i us ds)(SourceDiagnosticRecTargets.targetOutsideInst fe i us ds).
Proof.
 change(S.Same fe(S.bind(S.constant i)(fun found=>S.pure(outsideBody found us ds)))
 (SourceDiagnosticState.bind(SourceDiagnosticState.ret(SourceIndex.find fe i))(fun found=>outsideBody found us ds))).
 apply S.bind_same;[apply S.constant_same|intro;apply S.pure_same].
Qed.
Theorem major:forall p ctors pfvs fvs mty,
 S.Same fe(targetMajorOf p ctors pfvs fvs mty)(SourceDiagnosticRecTargets.targetMajorOf fe p ctors pfvs fvs mty).
Proof.
 intros;unfold targetMajorOf,SourceDiagnosticRecTargets.targetMajorOf;destruct(getAppFn mty)as[bi|fi ann|u|i us|first second|dom body|dom body|ty value body|lit|sn idx subject];try apply SourcePromiseBlockOps.fail_same.
 destruct(B.findNameIdx _ _).
 - step;[apply SourcePromiseBlockOps.unwrap_same|];step;[apply SourcePromiseBlockOps.unwrap_same|];step;[apply SourcePromiseBlockOps.guard_same|apply SourcePromiseBlockOps.ret_same].
 - step;[apply SourcePromiseBlockOps.guard_same|];step;[apply SourcePromisePositivity.unwrap_same;
 change(N.Q.interpret _ (N.container i)(SourceIndex.find fe)(SourceIndex.rawTable fe)=
 nestContainer(SourcePromiseBlockContext.realize(SourcePromiseBlockContext.mkContext [] [] 0 [] [] LZero)(SourceIndex.find fe))i);
 apply N.container_exact|];step;[apply SourcePromiseBlockOps.guard_same|];step;[apply SourcePromiseBlockOps.guard_same|].
   step;[apply outside|];step;[apply SourcePromiseBlockOps.fueled_same|];step;[apply SourcePromiseBlockOps.guard_same|apply SourcePromiseBlockOps.ret_same].
Qed.
Variables(r:SourcePromiseBlockOps.Ops)(q:SourceDiagnosticBlockOps.Ops).
Hypothesis Same:SourcePromiseBlockOps.Related fe r q.
Theorem params:forall d absM pfvs xs ys,
 S.Same fe(targetParamsDefEq r d absM pfvs xs ys)(SourceDiagnosticRecTargets.targetParamsDefEq q fe d absM pfvs xs ys).
Proof.
 intros d absM pfvs xs;induction xs as[|x xs IH];intros[|y ys];cbn[targetParamsDefEq SourceDiagnosticRecTargets.targetParamsDefEq];try apply SourcePromiseBlockOps.ret_same.
 destruct(andb _ _);[|apply SourcePromiseBlockOps.ret_same];destruct(exprEq _ _);[apply IH|].
 step;[apply(SourcePromiseBlockOps.related_infer fe r q Same)|];step;[apply(SourcePromiseBlockOps.related_infer fe r q Same)|];apply S.bind_same;[apply(SourcePromiseBlockOps.related_defeq fe r q Same)|intros[];[apply IH|apply SourcePromiseBlockOps.ret_same]].
Qed.
Theorem class_match:forall p tys pfvs us ds vs es,
 S.Same fe(targetClassMatch r p tys pfvs us ds vs es)(SourceDiagnosticRecTargets.targetClassMatch q fe p tys pfvs us ds vs es).
Proof. intros;unfold targetClassMatch,SourceDiagnosticRecTargets.targetClassMatch;destruct(UniverseCompare.isEquivList us vs)as[[]|];try apply SourcePromiseBlockOps.ret_same;apply params. Qed.
Theorem normals:forall p tys pfvs us ds ctors es,
 S.Same fe(targetMajorNfs r p tys pfvs us ds ctors es)(SourceDiagnosticRecTargets.targetMajorNfs q fe p tys pfvs us ds ctors es).
Proof.
 intros p tys pfvs us ds ctors es;induction es;cbn[targetMajorNfs SourceDiagnosticRecTargets.targetMajorNfs];[apply SourcePromiseBlockOps.ret_same|].
 step;[exact IHes|];destruct(existsb _ _);[step;[apply class_match|apply SourcePromiseBlockOps.ret_same]|apply SourcePromiseBlockOps.ret_same].
Qed.
Theorem pin_types:forall d xs,S.Same fe(targetPinTys r d xs)(SourceDiagnosticRecTargets.targetPinTys q fe d xs).
Proof. intros d xs;induction xs;cbn[targetPinTys SourceDiagnosticRecTargets.targetPinTys];[apply SourcePromiseBlockOps.ret_same|];step;[apply(SourcePromiseBlockOps.related_infer fe r q Same)|exact IHxs]. Qed.
Theorem pins:forall rp m,S.Same fe(targetMajorPins r rp m)(SourceDiagnosticRecTargets.targetMajorPins q fe rp m).
Proof.
 intros;unfold targetMajorPins,SourceDiagnosticRecTargets.targetMajorPins;destruct(majorMember m);[apply SourcePromiseBlockOps.ret_same|].
 step;[apply pin_types|];step;[apply(SourcePromiseBlockOps.related_infer fe r q Same)|apply SourcePromiseBlockOps.ret_same].
Qed.
Theorem majors:forall p ctors pfvs keys,S.Same fe(classMajors r p ctors pfvs keys)(SourceDiagnosticRecTargets.classMajors q fe p ctors pfvs keys).
Proof.
 intros p ctors pfvs keys;induction keys;cbn[classMajors SourceDiagnosticRecTargets.classMajors];[apply SourcePromiseBlockOps.ret_same|].
 step;[apply major|];step;[apply pins|];step;[exact IHkeys|apply SourcePromiseBlockOps.ret_same].
Qed.
Theorem class_normals:forall p tys tbl ms,S.Same fe(classesNfs r p tys tbl ms)(SourceDiagnosticRecTargets.classesNfs q fe p tys tbl ms).
Proof.
 intros p tys tbl ms;induction ms;cbn[classesNfs SourceDiagnosticRecTargets.classesNfs];[apply SourcePromiseBlockOps.ret_same|].
 step;[apply normals|];step;[exact IHms|apply SourcePromiseBlockOps.ret_same].
Qed.
Theorem classes:forall p ps ctors,S.Same fe(checkBlockClasses r p ps ctors)(SourceDiagnosticRecTargets.checkBlockClasses q fe p ps ctors).
Proof.
 intros;unfold checkBlockClasses,SourceDiagnosticRecTargets.checkBlockClasses.
 step;[apply SourcePromisePositivity.unwrap_same;apply CR.exact|];step;[apply maps;intro;apply key_same|];step;[apply majors|];step;[apply SourcePromiseBlockOps.guard_same|apply SourcePromiseBlockOps.ret_same].
Qed.
Theorem k53 p tys mc tele majDom f:S.Same fe(targetK53 r p tys mc tele majDom f)(SourceDiagnosticRecTargets.targetK53 q fe p tys mc tele majDom f).
Proof.
 unfold targetK53,SourceDiagnosticRecTargets.targetK53;destruct(B.stripPis(List.length tele)f)as[[teleW leafW]|];[|apply SourcePromiseBlockOps.ret_same].
 destruct(negb _);[apply SourcePromiseBlockOps.ret_same|].
 destruct(getAppFn leafW),(getAppFn majDom);try apply SourcePromiseBlockOps.ret_same.
 destruct(andb _ _);[apply class_match|apply SourcePromiseBlockOps.ret_same].
Qed.
End Correspondence.
End SourcePromiseRecTargets.
Print Assumptions SourcePromiseRecTargets.classes.
Print Assumptions SourcePromiseRecTargets.k53.
