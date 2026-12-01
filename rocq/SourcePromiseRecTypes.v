(** Generated recursor type checking and stream validation as
    deferred queries, preserving distinct generated-type diagnostics. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat.
From ConLeche Require Import Syntax LevelCompare BlockParts BlockInstall BlockPositivity BlockRecursor BlockRecCheck
 SourceIndex SourceDiagnosticState SourceDiagnosticBlockOps SourceDiagnosticRecChecks
 SourcePromiseState SourcePromiseBlockOps SourcePromiseBlockFormers
 SourcePromiseQueryGuard SourcePromiseGuardQueries DisplayName ScanTypes.
Import ListNotations BlockInstallation BlockPositivity BlockRecursors GeneratedRecursorCheck SourcePromiseBlockOps SourcePromiseBlockFormers.
Unset Implicit Arguments.
Module SourcePromiseRecTypes.
Module S:=SourcePromiseState.
Module B:=InductiveBlocks.
Definition text:=ScanTypes.bytes.
Definition named prefix cv suffix:=text prefix++DisplayName.render(cv_name cv)++text suffix.
Definition unresolved location e:=
 if B.mentionsAnyConst[sorryAxName]e then text("use of the sorryAx axiom in "%string)++location
 else text("unknown constant in "%string)++location.
Local Open Scope promise_block_scope.
Definition formerBody m(found:option ConstantInfo):SourceDiagnosticState.CheckCM Expr:=match found with
 |Some(CIInd cv _)=>SourceDiagnosticBlockOps.ret(instantiateLevels(cv_lparams cv)(majorLevels m)(cv_type cv))
 |_=>SourceDiagnosticBlockOps.fail Internal MissingContainer(text("generated recursor: a class's former vanished"%string))end.
Definition classFormerTy cvs m:S.CheckCM Expr:=match majorMember m with
 |Some t=>ret(cv_type(nth t cvs B.defaultCV))
 |None=>S.bind(S.constant(majorInd m))(fun found=>S.pure(formerBody m found))end.
Definition classConstOk ops cv : S.CheckCM unit :=
  SourcePromiseQueryGuard.guard (SourcePromiseGuardQueries.test(cv_name cv)(fun found=>negb(isSome found))) Invalid DuplicateName(named("duplicate declaration "%string)cv(""%string)) ;;
  guard (negb (Name_mem (cv_name cv) reservedBasisNames)) Invalid ReservedName(named("reserved basis name "%string)cv(""%string)) ;;
  guard (Name_nodup (cv_lparams cv)) Invalid DuplicateLevels(named("duplicate universe parameters in "%string)cv(""%string)) ;;
  guard (looseBVarsBounded 0 (cv_type cv)) Internal LooseVariable(named("generated recursor: loose bound variable in type of "%string)cv(""%string)) ;;
  guard (negb (hasFvar (cv_type cv))) Internal FreeVariable(named("generated recursor: free variable in type of "%string)cv(""%string)) ;;
  guard (allLevelParamsDefined (cv_lparams cv) (cv_type cv)) Invalid UndeclaredLevel(named("undeclared universe parameter in type of "%string)cv(""%string)) ;;
  SourcePromiseQueryGuard.guard (SourcePromiseGuardQueries.resolution(cv_type cv)) (if B.mentionsAnyConst [sorryAxName] (cv_type cv) then Unsupported else Invalid) UnresolvedConstant(unresolved(named("type of "%string)cv(""%string))(cv_type cv)) ;;
  ty <- opInfer ops 0 (cv_type cv) ;; opEnsureSort ops 0 ty ;; ret tt.
Definition classRecTyOk ops g k rc cvi c : S.CheckCM ConstantVal :=
  let ci := nth c (genClasses g) defaultMajor in
  guard (B.rs_tgt rc =? match majorMember ci with Some t => t | None => k end) Invalid NonValidOccurrence(text("generated recursor: the recursor record's member is not its class's"%string)) ;;
  guard ((B.rs_rP rc =? genNumParams g+List.length (genSlots g)) && (B.rs_mI rc =? B.rs_rP rc+majorNumIndices ci)) Invalid ParameterMismatch(text("generated recursor: the recursor record's rule prefix or major index is not the generated one"%string)) ;;
  ty <- unwrap Internal FormerTelescope(text("generated recursor: recursor type"%string)) (classGenRecTy g c) ;;
  let cvg := mkConstantVal (cv_name (B.rs_cvR rc)) (cv_lparams (B.rs_cvR rc)) ty in
  classConstOk ops cvg ;;
  ok <- opDefEq ops 0 (cv_type cvi) (cv_type cvg) ;;
  guard ok Invalid FormerSort(named("generated recursor: the type of "%string)(B.rs_cvR rc)(" is not the generated one (official: invalid recursor)"%string)) ;; ret cvg.
Fixpoint classRecTysOk ops g k rcs cvs cs : S.CheckCM (list ConstantVal) :=
  match rcs,cvs,cs with [],_,_ => ret [] | rc::rcs,cv::cvs,c::cs =>
    x <- classRecTyOk ops g k rc cv c ;; xs <- classRecTysOk ops g k rcs cvs cs ;; ret (x::xs)
  | _,_,_ => fail Internal FormerTelescope(text("generated recursor: recursor list"%string)) end.
Fixpoint classStreamRecs ops rcs : S.CheckCM (list ConstantVal) :=
  match rcs with [] => ret [] | rc::rcs => checkConstantVal ops (B.rs_cvR rc) ;;
    cvs <- classStreamRecs ops rcs ;; ret (B.rs_cvR rc::cvs) end.

Section Correspondence.
Variable fe:SourceIndex.Indexed.
Theorem former cvs m:S.Same fe(classFormerTy cvs m)(SourceDiagnosticRecChecks.classFormerTy fe cvs m).
Proof.
 unfold classFormerTy,SourceDiagnosticRecChecks.classFormerTy;destruct(majorMember m);[apply SourcePromiseBlockOps.ret_same|].
 change(S.Same fe(S.bind(S.constant(majorInd m))(fun found=>S.pure(formerBody m found)))
 (SourceDiagnosticState.bind(SourceDiagnosticState.ret(SourceIndex.find fe(majorInd m)))(fun found=>formerBody m found))).
 apply S.bind_same;[apply S.constant_same|intro;apply S.pure_same].
Qed.
Variables(r:SourcePromiseBlockOps.Ops)(q:SourceDiagnosticBlockOps.Ops).
Hypothesis Same:SourcePromiseBlockOps.Related fe r q.
Ltac step:=apply S.bind_same;[|intro].
Theorem constant:forall cv,S.Same fe(classConstOk r cv)(SourceDiagnosticRecChecks.classConstOk q fe cv).
Proof.
 intros;unfold classConstOk,SourceDiagnosticRecChecks.classConstOk.
 step;[apply SourcePromiseQueryGuard.same;reflexivity|].
 do 5(step;[apply SourcePromiseBlockOps.guard_same|]).
 step;[apply SourcePromiseQueryGuard.same;apply SourcePromiseGuardQueries.resolution_exact|];step;[apply(SourcePromiseBlockOps.related_infer fe r q Same)|];step;[apply(SourcePromiseBlockOps.related_sort fe r q Same)|apply SourcePromiseBlockOps.ret_same].
Qed.
Theorem rec_type:forall g k rc cvi c,S.Same fe(classRecTyOk r g k rc cvi c)(SourceDiagnosticRecChecks.classRecTyOk q fe g k rc cvi c).
Proof.
 intros;unfold classRecTyOk,SourceDiagnosticRecChecks.classRecTyOk;step;[apply SourcePromiseBlockOps.guard_same|];step;[apply SourcePromiseBlockOps.guard_same|];step;[apply SourcePromiseBlockOps.unwrap_same|].
 step;[apply constant|];step;[apply(SourcePromiseBlockOps.related_defeq fe r q Same)|];step;[apply SourcePromiseBlockOps.guard_same|apply SourcePromiseBlockOps.ret_same].
Qed.
Theorem rec_types:forall g k rcs cvs cs,S.Same fe(classRecTysOk r g k rcs cvs cs)(SourceDiagnosticRecChecks.classRecTysOk q fe g k rcs cvs cs).
Proof.
 intros g k rcs;induction rcs;intros[|cv cvs][|c cs];cbn[classRecTysOk SourceDiagnosticRecChecks.classRecTysOk];try apply SourcePromiseBlockOps.ret_same;try apply SourcePromiseBlockOps.fail_same.
 step;[apply rec_type|];step;[apply IHrcs|apply SourcePromiseBlockOps.ret_same].
Qed.
Theorem stream:forall rcs,S.Same fe(classStreamRecs r rcs)(SourceDiagnosticRecChecks.classStreamRecs q fe rcs).
Proof.
 intros rcs;induction rcs;cbn[classStreamRecs SourceDiagnosticRecChecks.classStreamRecs];[apply SourcePromiseBlockOps.ret_same|].
 step;[apply SourcePromiseBlockFormers.constant_same;exact Same|];step;[exact IHrcs|apply SourcePromiseBlockOps.ret_same].
Qed.
End Correspondence.
End SourcePromiseRecTypes.
Print Assumptions SourcePromiseRecTypes.rec_types.
Print Assumptions SourcePromiseRecTypes.stream.
