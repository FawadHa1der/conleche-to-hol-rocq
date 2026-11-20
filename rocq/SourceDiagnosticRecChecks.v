(** Generated type and rule checks with the actual source's names,
    unresolved-constant diagnostics and lambda-telescope error text. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat.
From ConLeche Require Import Syntax LevelCompare BlockParts BlockInstall BlockPositivity BlockRecursor BlockRecCheck
 SourceIndex CachedGuards CachedBlockRecCheck SourceDiagnosticState SourceDiagnosticBlockOps SourceDiagnosticBlockFormers DisplayName ScanTypes.
Import ListNotations BlockInstallation BlockPositivity BlockRecursors GeneratedRecursorCheck SourceDiagnosticBlockOps SourceDiagnosticBlockFormers.
Unset Implicit Arguments.
Module SourceDiagnosticRecChecks.
Module S:=SourceDiagnosticState.
Module O:=SourceDiagnosticBlockOps.
Module F:=SourceDiagnosticBlockFormers.
Module K:=CachedBlockRecCheck.
Module B:=InductiveBlocks.
Definition text:=ScanTypes.bytes.
Definition named prefix cv suffix:=text prefix++DisplayName.render(cv_name cv)++text suffix.
Definition unresolved location e:=
 if B.mentionsAnyConst[sorryAxName]e then text("use of the sorryAx axiom in "%string)++location
 else text("unknown constant in "%string)++location.
Local Open Scope diagnostic_block_scope.
Definition classFormerTy env cvs m : S.CheckCM Expr :=
  match majorMember m with Some t => ret (cv_type (nth t cvs B.defaultCV))
  | None => match SourceIndex.find env (majorInd m) with Some (CIInd cv _) => ret (instantiateLevels (cv_lparams cv) (majorLevels m) (cv_type cv))
    | _ => fail Internal MissingContainer(text("generated recursor: a class's former vanished"%string)) end end.
Definition classConstOk ops env cv : S.CheckCM unit :=
  guard (negb (isSome (SourceIndex.find env (cv_name cv)))) Invalid DuplicateName(named("duplicate declaration "%string)cv(""%string)) ;;
  guard (negb (Name_mem (cv_name cv) reservedBasisNames)) Invalid ReservedName(named("reserved basis name "%string)cv(""%string)) ;;
  guard (Name_nodup (cv_lparams cv)) Invalid DuplicateLevels(named("duplicate universe parameters in "%string)cv(""%string)) ;;
  guard (looseBVarsBounded 0 (cv_type cv)) Internal LooseVariable(named("generated recursor: loose bound variable in type of "%string)cv(""%string)) ;;
  guard (negb (hasFvar (cv_type cv))) Internal FreeVariable(named("generated recursor: free variable in type of "%string)cv(""%string)) ;;
  guard (allLevelParamsDefined (cv_lparams cv) (cv_type cv)) Invalid UndeclaredLevel(named("undeclared universe parameter in type of "%string)cv(""%string)) ;;
  guard (CachedGuards.constsResolveFP env (cv_type cv)) (if B.mentionsAnyConst [sorryAxName] (cv_type cv) then Unsupported else Invalid) UnresolvedConstant(unresolved(named("type of "%string)cv(""%string))(cv_type cv)) ;;
  ty <- opInfer ops env 0 (cv_type cv) ;; opEnsureSort ops env 0 ty ;; ret tt.
Definition classRecTyOk ops env g k rc cvi c : S.CheckCM ConstantVal :=
  let ci := nth c (genClasses g) defaultMajor in
  guard (B.rs_tgt rc =? match majorMember ci with Some t => t | None => k end) Invalid NonValidOccurrence(text("generated recursor: the recursor record's member is not its class's"%string)) ;;
  guard ((B.rs_rP rc =? genNumParams g+List.length (genSlots g)) && (B.rs_mI rc =? B.rs_rP rc+majorNumIndices ci)) Invalid ParameterMismatch(text("generated recursor: the recursor record's rule prefix or major index is not the generated one"%string)) ;;
  ty <- unwrap Internal FormerTelescope(text("generated recursor: recursor type"%string)) (classGenRecTy g c) ;;
  let cvg := mkConstantVal (cv_name (B.rs_cvR rc)) (cv_lparams (B.rs_cvR rc)) ty in
  classConstOk ops env cvg ;;
  ok <- opDefEq ops env 0 (cv_type cvi) (cv_type cvg) ;;
  guard ok Invalid FormerSort(named("generated recursor: the type of "%string)(B.rs_cvR rc)(" is not the generated one (official: invalid recursor)"%string)) ;; ret cvg.
Fixpoint classRecTysOk ops env g k rcs cvs cs : S.CheckCM (list ConstantVal) :=
  match rcs,cvs,cs with [],_,_ => ret [] | rc::rcs,cv::cvs,c::cs =>
    x <- classRecTyOk ops env g k rc cv c ;; xs <- classRecTysOk ops env g k rcs cvs cs ;; ret (x::xs)
  | _,_,_ => fail Internal FormerTelescope(text("generated recursor: recursor list"%string)) end.
Definition classRuleOk ops envT envR cv n gen : S.CheckCM Expr :=
  guard (looseBVarsBounded 0 gen && negb (hasFvar gen)) Internal LooseVariable(named("generated recursor: a rule of "%string)cv(" is not closed"%string)) ;;
  guard (allLevelParamsDefined (cv_lparams cv) gen) Internal UndeclaredLevel(named("generated recursor: a rule of "%string)cv(" names an undeclared universe parameter"%string)) ;;
  guard (CachedGuards.constsResolveFP envR gen) (if B.mentionsAnyConst [sorryAxName] gen then Unsupported else Invalid) UnresolvedConstant(unresolved(named("generated rule of "%string)cv(""%string))gen) ;;
  opInfer ops envR 0 gen ;;
  q <- unwrap Internal CtorTelescope(named("generated recursor: a rule of "%string)cv(" is not a "%string)++[955]++text("-telescope over the recursor's prefix and the constructor's fields"%string)) (stripLams n gen) ;;
  guard (forallb (CachedGuards.constsResolveFP envT) (fst q)) (if B.mentionsAnyConst [sorryAxName] gen then Unsupported else Invalid) UnresolvedConstant(unresolved(named("the domains of a generated rule of "%string)cv(""%string))gen) ;;
  ret gen.
Fixpoint classRulesOk ops envT envR g recOf cv c xs : S.CheckCM (list Expr) :=
  match xs with [] => ret [] | x::xs =>
    gen <- unwrap Invalid MissingContainer(named("generated recursor: the rule of "%string)(ctorVal x)(" calls a class whose recursor the stream omits (official: unknown constant)"%string)) (classGenRule g recOf (map LParam (cv_lparams cv)) c x) ;;
    r <- classRuleOk ops envT envR cv (genNumParams g+List.length (genSlots g)+ctorNumFields x) gen ;;
    rs <- classRulesOk ops envT envR g recOf cv c xs ;; ret (r::rs) end.
Fixpoint classRecsRulesOk ops envT envR g recOf cvs cs : S.CheckCM (list (ConstantVal*(TargetMajor*list Expr))) :=
  match cvs,cs with cv::cvs,c::cs =>
    rhss <- classRulesOk ops envT envR g recOf cv c (nth c (genCtors g) []) ;;
    xs <- classRecsRulesOk ops envT envR g recOf cvs cs ;;
    ret ((cv,(nth c (genClasses g) defaultMajor,rhss))::xs)
  | _,_ => ret [] end.
Fixpoint classStreamRecs ops env rcs : S.CheckCM (list ConstantVal) :=
  match rcs with [] => ret [] | rc::rcs => checkConstantVal ops env (B.rs_cvR rc) ;;
    cvs <- classStreamRecs ops env rcs ;; ret (B.rs_cvR rc::cvs) end.

Ltac step:=apply S.bind_refines;[|intro].
Theorem former:forall env cvs m,S.Refines(classFormerTy env cvs m)(K.classFormerTy env cvs m).
Proof.
 intros;unfold classFormerTy,K.classFormerTy;destruct(majorMember m);[apply O.ret_refines|].
 destruct(SourceIndex.find env(majorInd m))as[ci|];[destruct ci|];try apply O.fail_refines;apply O.ret_refines.
Qed.
Section Correspondence.
Variables(r:O.Ops)(q:CachedBlockOps.CachedBlockOps.Ops).
Hypothesis Same:O.Related r q.
Theorem constant:forall env cv,S.Refines(classConstOk r env cv)(K.classConstOk q env cv).
Proof.
 intros;unfold classConstOk,K.classConstOk.
 repeat(step;[apply O.guard_refines|]);step;[apply(O.related_infer r q Same)|];step;[apply(O.related_sort r q Same)|apply O.ret_refines].
Qed.
Theorem rec_type:forall env g k rc cvi c,S.Refines(classRecTyOk r env g k rc cvi c)(K.classRecTyOk q env g k rc cvi c).
Proof.
 intros;unfold classRecTyOk,K.classRecTyOk;step;[apply O.guard_refines|];step;[apply O.guard_refines|];step;[apply O.unwrap_refines|].
 step;[apply constant|];step;[apply(O.related_defeq r q Same)|];step;[apply O.guard_refines|apply O.ret_refines].
Qed.
Theorem rec_types:forall env g k rcs cvs cs,S.Refines(classRecTysOk r env g k rcs cvs cs)(K.classRecTysOk q env g k rcs cvs cs).
Proof.
 intros env g k rcs;induction rcs;intros[|cv cvs][|c cs];cbn[classRecTysOk K.classRecTysOk];try apply O.ret_refines;try apply O.fail_refines.
 step;[apply rec_type|];step;[apply IHrcs|apply O.ret_refines].
Qed.
Theorem stream:forall env rcs,S.Refines(classStreamRecs r env rcs)(K.classStreamRecs q env rcs).
Proof.
 intros env rcs;induction rcs;cbn[classStreamRecs K.classStreamRecs];[apply O.ret_refines|].
 step;[apply F.constant_refines;exact Same|];step;[exact IHrcs|apply O.ret_refines].
Qed.
Theorem rule:forall feT feR cv n gen,S.Refines(classRuleOk r feT feR cv n gen)(K.classRuleOk q feT feR cv n gen).
Proof.
 intros;unfold classRuleOk,K.classRuleOk.
 do 3(step;[apply O.guard_refines|]);step;[apply(O.related_infer r q Same)|];step;[apply O.unwrap_refines|];step;[apply O.guard_refines|apply O.ret_refines].
Qed.
Theorem rules:forall feT feR g recOf cv c xs,S.Refines(classRulesOk r feT feR g recOf cv c xs)(K.classRulesOk q feT feR g recOf cv c xs).
Proof.
 intros feT feR g recOf cv c xs;induction xs;cbn[classRulesOk K.classRulesOk];[apply O.ret_refines|].
 step;[apply O.unwrap_refines|];step;[apply rule|];step;[exact IHxs|apply O.ret_refines].
Qed.
Theorem recursors:forall feT feR g recOf cvs cs,S.Refines(classRecsRulesOk r feT feR g recOf cvs cs)(K.classRecsRulesOk q feT feR g recOf cvs cs).
Proof.
 intros feT feR g recOf cvs;induction cvs;intros[|c cs];cbn[classRecsRulesOk K.classRecsRulesOk];try apply O.ret_refines.
 step;[apply rules|];step;[apply IHcvs|apply O.ret_refines].
Qed.
End Correspondence.
End SourceDiagnosticRecChecks.
Print Assumptions SourceDiagnosticRecChecks.rec_types.
Print Assumptions SourceDiagnosticRecChecks.recursors.
