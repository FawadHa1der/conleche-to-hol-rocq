(** Source generated-constructor diagnostics. The actual constructor name
    and sequential field index survive every minor/node agreement check. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat.
From ConLeche Require Import Syntax LevelCompare BlockParts BlockInstall BlockPositivity BlockRecursor BlockRecCheck
 SourceIndex CachedBlockRecCheck SourceDiagnosticState SourceDiagnosticBlockOps SourceDiagnosticRecData
 SourceDiagnosticRecTargets SourceDiagnosticValues DisplayName ScanDecimalRender ScanTypes.
Import ListNotations BlockInstallation BlockPositivity BlockRecursors GeneratedRecursorCheck SourceDiagnosticBlockOps SourceDiagnosticRecTargets.
Unset Implicit Arguments.
Module SourceDiagnosticRecConstructors.
Module S:=SourceDiagnosticState.
Module O:=SourceDiagnosticBlockOps.
Module D:=SourceDiagnosticRecData.
Module T:=SourceDiagnosticRecTargets.
Module K:=CachedBlockRecCheck.
Module B:=InductiveBlocks.
Definition text:=ScanTypes.bytes.
Definition fieldText i ctor suffix:=text("generated recursor: field "%string)++ScanDecimalRender.digits i++text(" of "%string)++DisplayName.render ctor++text suffix.
Local Open Scope diagnostic_block_scope.
Definition classMinorSlot rd c ctor:=S.lift(D.classMinorSlot rd c ctor).
Definition classFieldsOf p ctor ihs i fs:=S.lift(D.classFieldsOf p ctor ihs i fs).
Fixpoint classNodesAgree ops env p formerTys mc tele leaf fvs i ctor es : S.CheckCM unit :=
  match es with [] => ret tt | e::es =>
    f <- unwrap Invalid CtorTelescope(text("generated recursor: a recorded normal form of "%string)++DisplayName.render ctor++text(" is too short"%string)) (nth_error (match targetPiDomsWith fvs (nfType e) with Some xs => xs | None => [] end) i) ;;
    ok <- targetK53 ops env p formerTys mc tele leaf f ;;
    guard ok Invalid NonValidOccurrence(fieldText i ctor(" does not land at its inductive hypothesis's class at every node of the positivity check (official: invalid recursor)"%string)) ;; classNodesAgree ops env p formerTys mc tele leaf fvs i ctor es end.
Fixpoint classFieldsAgree ops env p formerTys ms fvs ctor es i ks : S.CheckCM unit :=
  match ks with [] => ret tt | FieldOrdinary::ks => classFieldsAgree ops env p formerTys ms fvs ctor es (S i) ks
  | FieldRecursive t tele::ks =>
    q <- unwrap Internal CtorTelescope(text("generated recursor: field telescope"%string)) (B.stripPis tele (fvarTypeD (nth i fvs defaultExpr))) ;;
    guard (classLeafAt (nth t ms defaultMajor) (snd q)) Invalid NonValidOccurrence(fieldText i ctor(" does not end in its inductive hypothesis's class (official: invalid recursor)"%string)) ;;
    classNodesAgree ops env p formerTys (nth t ms defaultMajor) (fst q) (snd q) fvs i ctor es ;;
    classFieldsAgree ops env p formerTys ms fvs ctor es (S i) ks end.
Definition classCtorOf ops env p formerTys rd ms c ca : S.CheckCM ClassCtor :=
  let es := filter (fun e => Name_eqb (nfCtor e) (cv_name (fst ca))) (majorNfs (nth c ms defaultMajor)) in
  e0 <- unwrap Internal CtorTelescope(text("generated recursor: the constructor "%string)++DisplayName.render(cv_name(fst ca))++text(" of a class has no entry in the positivity check's table"%string)) (hd_error es) ;;
  q <- classMinorSlot rd c (cv_name (fst ca)) ;;
  oq <- unwrap Internal CtorTelescope(text("generated recursor: datum telescope"%string)) (openPisAtFvars (snd ca) (nfType e0) (B.bs_nP p+B.blockK p)) ;;
  ks <- classFieldsOf p (cv_name(fst ca)) (snd q) 0 (fst oq) ;;
  classFieldsAgree ops env p formerTys ms (fst oq)(cv_name(fst ca)) es 0 ks ;;
  let m := nth c ms defaultMajor in
  tyd <- unwrap Internal ContainerParameters(text("generated recursor: constructor parameter telescope"%string)) (instPisWith (majorArgs m) (targetCtorAt m (fst ca))) ;;
  ret (mkClassCtor (fst ca) (snd ca) ks tyd (nfType e0)).
Definition classCtorsOf ops env p formerTys rd ms c := resultMapM (classCtorOf ops env p formerTys rd ms c).
Fixpoint classesCtors ops env p formerTys rd ms c targets : S.CheckCM (list (list ClassCtor)) :=
  match targets with [] => ret [] | m::rest =>
    xs <- classCtorsOf ops env p formerTys rd ms c (majorCtors m) ;;
    xss <- classesCtors ops env p formerTys rd ms (S c) rest ;; ret (xs::xss) end.

Lemma minor_refines rd c ctor:S.Refines(classMinorSlot rd c ctor)(K.classMinorSlot rd c ctor).
Proof. apply SourceDiagnosticValues.lift_same,D.minor_erasure. Qed.
Lemma fields_refines p ctor ihs i fs:S.Refines(classFieldsOf p ctor ihs i fs)(K.classFieldsOf p ihs i fs).
Proof. apply SourceDiagnosticValues.lift_same,D.fields_erasure. Qed.
Ltac step:=apply S.bind_refines;[|intro].
Section Correspondence.
Variables(r:O.Ops)(q:CachedBlockOps.CachedBlockOps.Ops).
Hypothesis Same:O.Related r q.
Theorem nodes:forall env p tys mc tele leaf fvs i ctor es,
 S.Refines(classNodesAgree r env p tys mc tele leaf fvs i ctor es)(K.classNodesAgree q env p tys mc tele leaf fvs i es).
Proof.
 intros env p tys mc tele leaf fvs i ctor es;induction es;cbn[classNodesAgree K.classNodesAgree];[apply O.ret_refines|].
 step;[apply O.unwrap_refines|];step;[apply T.k53;exact Same|];step;[apply O.guard_refines|exact IHes].
Qed.
Theorem fields:forall env p tys ms fvs ctor es i ks,
 S.Refines(classFieldsAgree r env p tys ms fvs ctor es i ks)(K.classFieldsAgree q env p tys ms fvs es i ks).
Proof.
 intros env p tys ms fvs ctor es i ks;revert i;induction ks as[|k ks IH];intro i;cbn[classFieldsAgree K.classFieldsAgree];[apply O.ret_refines|].
 destruct k;[apply IH|];step;[apply O.unwrap_refines|];step;[apply O.guard_refines|];step;[apply nodes|apply IH].
Qed.
Theorem ctor:forall env p tys rd ms c ca,
 S.Refines(classCtorOf r env p tys rd ms c ca)(K.classCtorOf q env p tys rd ms c ca).
Proof.
 intros;unfold classCtorOf,K.classCtorOf;step;[apply O.unwrap_refines|];step;[apply minor_refines|];step;[apply O.unwrap_refines|].
 step;[apply fields_refines|];step;[apply fields|];step;[apply O.unwrap_refines|apply O.ret_refines].
Qed.
Theorem ctors:forall env p tys rd ms c cs,
 S.Refines(classCtorsOf r env p tys rd ms c cs)(K.classCtorsOf q env p tys rd ms c cs).
Proof. intros;apply T.maps;intro;apply ctor. Qed.
Theorem all_ctors:forall env p tys rd ms c targets,
 S.Refines(classesCtors r env p tys rd ms c targets)(K.classesCtors q env p tys rd ms c targets).
Proof.
 intros env p tys rd ms c targets;revert c;induction targets;intro c;cbn[classesCtors K.classesCtors];[apply O.ret_refines|].
 step;[apply ctors|];step;[apply IHtargets|apply O.ret_refines].
Qed.
End Correspondence.
End SourceDiagnosticRecConstructors.
Print Assumptions SourceDiagnosticRecConstructors.all_ctors.
