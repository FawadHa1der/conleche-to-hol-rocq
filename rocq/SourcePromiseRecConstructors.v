(** Generated constructor field/node agreement uses the actual
    deferred core and class matching, retaining every constructor name
    and sequential field index in diagnostics. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat.
From ConLeche Require Import Syntax LevelCompare BlockParts BlockInstall BlockPositivity BlockRecursor BlockRecCheck
 SourceIndex SourceDiagnosticState SourceDiagnosticBlockOps SourceDiagnosticRecData SourceDiagnosticRecConstructors
 SourcePromiseState SourcePromiseBlockOps SourcePromiseRecTargets DisplayName ScanDecimalRender ScanTypes.
Import ListNotations BlockInstallation BlockPositivity BlockRecursors GeneratedRecursorCheck SourcePromiseBlockOps SourcePromiseRecTargets.
Unset Implicit Arguments.
Module SourcePromiseRecConstructors.
Module S:=SourcePromiseState.
Module D:=SourceDiagnosticRecData.
Module B:=InductiveBlocks.
Definition text:=ScanTypes.bytes.
Definition fieldText i ctor suffix:=text("generated recursor: field "%string)++ScanDecimalRender.digits i++text(" of "%string)++DisplayName.render ctor++text suffix.
Local Open Scope promise_block_scope.
Definition classMinorSlot rd c ctor:=S.lift(D.classMinorSlot rd c ctor).
Definition classFieldsOf p ctor ihs i fs:=S.lift(D.classFieldsOf p ctor ihs i fs).
Fixpoint classNodesAgree ops p formerTys mc tele leaf fvs i ctor es : S.CheckCM unit :=
  match es with [] => ret tt | e::es =>
    f <- unwrap Invalid CtorTelescope(text("generated recursor: a recorded normal form of "%string)++DisplayName.render ctor++text(" is too short"%string)) (nth_error (match targetPiDomsWith fvs (nfType e) with Some xs => xs | None => [] end) i) ;;
    ok <- targetK53 ops p formerTys mc tele leaf f ;;
    guard ok Invalid NonValidOccurrence(fieldText i ctor(" does not land at its inductive hypothesis's class at every node of the positivity check (official: invalid recursor)"%string)) ;; classNodesAgree ops p formerTys mc tele leaf fvs i ctor es end.
Fixpoint classFieldsAgree ops p formerTys ms fvs ctor es i ks : S.CheckCM unit :=
  match ks with [] => ret tt | FieldOrdinary::ks => classFieldsAgree ops p formerTys ms fvs ctor es (S i) ks
  | FieldRecursive t tele::ks =>
    q <- unwrap Internal CtorTelescope(text("generated recursor: field telescope"%string)) (B.stripPis tele (fvarTypeD (nth i fvs defaultExpr))) ;;
    guard (classLeafAt (nth t ms defaultMajor) (snd q)) Invalid NonValidOccurrence(fieldText i ctor(" does not end in its inductive hypothesis's class (official: invalid recursor)"%string)) ;;
    classNodesAgree ops p formerTys (nth t ms defaultMajor) (fst q) (snd q) fvs i ctor es ;;
    classFieldsAgree ops p formerTys ms fvs ctor es (S i) ks end.
Definition classCtorOf ops p formerTys rd ms c ca : S.CheckCM ClassCtor :=
  let es := filter (fun e => Name_eqb (nfCtor e) (cv_name (fst ca))) (majorNfs (nth c ms defaultMajor)) in
  e0 <- unwrap Internal CtorTelescope(text("generated recursor: the constructor "%string)++DisplayName.render(cv_name(fst ca))++text(" of a class has no entry in the positivity check's table"%string)) (hd_error es) ;;
  q <- classMinorSlot rd c (cv_name (fst ca)) ;;
  oq <- unwrap Internal CtorTelescope(text("generated recursor: datum telescope"%string)) (openPisAtFvars (snd ca) (nfType e0) (B.bs_nP p+B.blockK p)) ;;
  ks <- classFieldsOf p (cv_name(fst ca)) (snd q) 0 (fst oq) ;;
  classFieldsAgree ops p formerTys ms (fst oq)(cv_name(fst ca)) es 0 ks ;;
  let m := nth c ms defaultMajor in
  tyd <- unwrap Internal ContainerParameters(text("generated recursor: constructor parameter telescope"%string)) (instPisWith (majorArgs m) (targetCtorAt m (fst ca))) ;;
  ret (mkClassCtor (fst ca) (snd ca) ks tyd (nfType e0)).
Definition classCtorsOf ops p formerTys rd ms c := resultMapM (classCtorOf ops p formerTys rd ms c).
Fixpoint classesCtors ops p formerTys rd ms c targets : S.CheckCM (list (list ClassCtor)) :=
  match targets with [] => ret [] | m::rest =>
    xs <- classCtorsOf ops p formerTys rd ms c (majorCtors m) ;;
    xss <- classesCtors ops p formerTys rd ms (S c) rest ;; ret (xs::xss) end.

Section Correspondence.
Variable fe:SourceIndex.Indexed.
Lemma minor_same rd c ctor:S.Same fe(classMinorSlot rd c ctor)(SourceDiagnosticRecConstructors.classMinorSlot rd c ctor).
Proof. apply S.lift_same. Qed.
Lemma fields_same p ctor ihs i fs:S.Same fe(classFieldsOf p ctor ihs i fs)(SourceDiagnosticRecConstructors.classFieldsOf p ctor ihs i fs).
Proof. apply S.lift_same. Qed.
Ltac step:=apply S.bind_same;[|intro].
Variables(r:SourcePromiseBlockOps.Ops)(q:SourceDiagnosticBlockOps.Ops).
Hypothesis Same:SourcePromiseBlockOps.Related fe r q.
Theorem nodes:forall p tys mc tele leaf fvs i ctor es,
 S.Same fe(classNodesAgree r p tys mc tele leaf fvs i ctor es)(SourceDiagnosticRecConstructors.classNodesAgree q fe p tys mc tele leaf fvs i ctor es).
Proof.
 intros p tys mc tele leaf fvs i ctor es;induction es;cbn[classNodesAgree SourceDiagnosticRecConstructors.classNodesAgree];[apply SourcePromiseBlockOps.ret_same|].
 step;[apply SourcePromiseBlockOps.unwrap_same|];step;[apply SourcePromiseRecTargets.k53;exact Same|];step;[apply SourcePromiseBlockOps.guard_same|exact IHes].
Qed.
Theorem fields:forall p tys ms fvs ctor es i ks,
 S.Same fe(classFieldsAgree r p tys ms fvs ctor es i ks)(SourceDiagnosticRecConstructors.classFieldsAgree q fe p tys ms fvs ctor es i ks).
Proof.
 intros p tys ms fvs ctor es i ks;revert i;induction ks as[|k ks IH];intro i;cbn[classFieldsAgree SourceDiagnosticRecConstructors.classFieldsAgree];[apply SourcePromiseBlockOps.ret_same|].
 destruct k;[apply IH|];step;[apply SourcePromiseBlockOps.unwrap_same|];step;[apply SourcePromiseBlockOps.guard_same|];step;[apply nodes|apply IH].
Qed.
Theorem ctor:forall p tys rd ms c ca,
 S.Same fe(classCtorOf r p tys rd ms c ca)(SourceDiagnosticRecConstructors.classCtorOf q fe p tys rd ms c ca).
Proof.
 intros;unfold classCtorOf,SourceDiagnosticRecConstructors.classCtorOf;step;[apply SourcePromiseBlockOps.unwrap_same|];step;[apply minor_same|];step;[apply SourcePromiseBlockOps.unwrap_same|].
 step;[apply fields_same|];step;[apply fields|];step;[apply SourcePromiseBlockOps.unwrap_same|apply SourcePromiseBlockOps.ret_same].
Qed.
Theorem ctors:forall p tys rd ms c cs,
 S.Same fe(classCtorsOf r p tys rd ms c cs)(SourceDiagnosticRecConstructors.classCtorsOf q fe p tys rd ms c cs).
Proof. intros;apply SourcePromiseRecTargets.maps;intro;apply ctor. Qed.
Theorem all_ctors:forall p tys rd ms c targets,
 S.Same fe(classesCtors r p tys rd ms c targets)(SourceDiagnosticRecConstructors.classesCtors q fe p tys rd ms c targets).
Proof.
 intros p tys rd ms c targets;revert c;induction targets;intro c;cbn[classesCtors SourceDiagnosticRecConstructors.classesCtors];[apply SourcePromiseBlockOps.ret_same|].
 step;[apply ctors|];step;[apply IHtargets|apply SourcePromiseBlockOps.ret_same].
Qed.
End Correspondence.
End SourcePromiseRecConstructors.
Print Assumptions SourcePromiseRecConstructors.all_ctors.
