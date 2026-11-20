(** Complete rich generated-recursion stage at the constructed shared
    core and actual rule-less overlay, with both environment flushes. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat.
From ConLeche Require Import Syntax LevelCompare BlockParts BlockInstall BlockPositivity BlockRecursor BlockRecCheck
 SourceIndex CachedBlockRecCheck SourceDiagnosticState SourceDiagnosticBlockOps SourceDiagnosticRecData
 SourceDiagnosticRecTargets SourceDiagnosticRecConstructors SourceDiagnosticRecChecks SourceDiagnosticValues ScanTypes.
Import ListNotations BlockInstallation BlockPositivity BlockRecursors GeneratedRecursorCheck SourceDiagnosticBlockOps
 SourceDiagnosticRecTargets SourceDiagnosticRecConstructors SourceDiagnosticRecChecks.
Unset Implicit Arguments.
Module SourceDiagnosticGeneration.
Module S:=SourceDiagnosticState.
Module O:=SourceDiagnosticBlockOps.
Module D:=SourceDiagnosticRecData.
Module T:=SourceDiagnosticRecTargets.
Module C:=SourceDiagnosticRecConstructors.
Module R:=SourceDiagnosticRecChecks.
Module K:=CachedBlockRecCheck.
Module B:=InductiveBlocks.
Definition text:=ScanTypes.bytes.
Definition targetRecPins p block:=S.lift(D.targetRecPins p block).
Local Open Scope diagnostic_block_scope.
Definition genRecCheck mode fuel env p nested params tbl rd ms cvs block : S.CheckCM (list (ConstantVal*(TargetMajor*list Expr))) :=
  targetRecPins p block ;;
  let ops:=SourceDiagnosticBlockOps.shared mode fuel env in
  stream <- classStreamRecs ops env (B.bs_recs p) ;;
  guard (0 <? B.blockK p) Invalid NoFormer(text("generated recursor: the block declares no family"%string)) ;;
  guard (negb (B.bs_large p && negb (blockLargeElimAllowed p (nested || existsb (fun m => negb (isSome (majorMember m))) ms)))) Invalid LargePropElimination(text("generated recursor: large eliminator on a block whose sort may be Prop (official: elim_only_at_universe_zero)"%string)) ;;
  let formerTys := map cv_type cvs in
  ms <- classesNfs ops env p formerTys tbl ms ;;
  ctors <- classesCtors ops env p formerTys rd ms 0 ms ;;
  guard (List.length (filter isMinor (readSlots rd)) =? fold_right Nat.add 0 (map (@List.length ClassCtor) ctors)) Invalid ParameterMismatch(text("generated recursor: the recursors' prefix has a minor premise for no constructor of a class (official: invalid recursor)"%string)) ;;
  tys <- resultMapM (classFormerTy env cvs) ms ;;
  let g0 := mkClassGen (B.bs_nP p) params ms tys (readSlots rd) ctors (structElimLevel (B.bs_elim p) (B.bs_large p)) [] in
  pre <- unwrap Internal FormerTelescope(text("generated recursor: recursor prefix"%string)) (prefixBinders g0) ;;
  let g := genWithPrefix g0 pre in
  gens <- classRecTysOk ops env g (B.blockK p) (B.bs_recs p) stream (readClasses rd) ;;
  let envR := K.classFeROvl p ms gens (readClasses rd) env in
  S.flush ;;
  out <- classRecsRulesOk (SourceDiagnosticBlockOps.rule mode fuel envR) env envR g (classRecOf (readClasses rd) gens) gens (readClasses rd) ;;
  S.flush ;;ret out.


Theorem pins_refine p block:S.Refines(targetRecPins p block)(K.targetRecPins p block).
Proof. apply SourceDiagnosticValues.lift_same,D.pins_erasure. Qed.
Ltac step:=apply S.bind_refines;[|intro].
Theorem refines mode fuel env p nested params tbl rd ms cvs block:
 S.Refines(genRecCheck mode fuel env p nested params tbl rd ms cvs block)
 (K.genRecCheck(K.shadow mode fuel)env p nested params tbl rd ms cvs block).
Proof.
 unfold genRecCheck,K.genRecCheck,K.shadow;cbn[K.opsAt K.opsRuleR K.flush K.ruleEnv].
 step;[apply pins_refine|];step;[apply R.stream;apply O.shared_related|].
 do 2(step;[apply O.guard_refines|]).
 step;[apply T.class_normals;apply O.shared_related|].
 step;[apply C.all_ctors;apply O.shared_related|].
 step;[apply O.guard_refines|].
 step;[apply T.maps;intro;apply R.former|].
 step;[apply O.unwrap_refines|].
 step;[apply R.rec_types;apply O.shared_related|].
 step;[apply S.flush_refines|].
 step;[apply R.recursors;apply O.rule_related|].
 step;[apply S.flush_refines|apply O.ret_refines].
Qed.
End SourceDiagnosticGeneration.
Print Assumptions SourceDiagnosticGeneration.refines.
