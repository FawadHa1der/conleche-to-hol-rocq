(** Complete generated recursor validation through deferred reads.
    The executable shared core and rule overlay are constructed here;
    explicit source flushes and both historical read views are retained. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat.
From ConLeche Require Import Syntax LevelCompare BlockParts BlockInstall BlockPositivity BlockRecursor BlockRecCheck
 SourceIndex SourceIndexBelow CachedBlockRecCheck SourceDiagnosticState SourceDiagnosticBlockOps SourceDiagnosticRecData SourceDiagnosticGeneration
 SourcePromiseState SourcePromiseBlockOps SourcePromiseBlockViews SourcePromiseRecTargets SourcePromiseRecConstructors
 SourcePromiseRecTypes SourcePromiseRecRules SourcePromiseGuardQueries SourcePromiseOverlayQueries ScanTypes.
Import ListNotations BlockInstallation BlockPositivity BlockRecursors GeneratedRecursorCheck SourcePromiseBlockOps
 SourcePromiseRecTargets SourcePromiseRecConstructors SourcePromiseRecTypes SourcePromiseRecRules.
Unset Implicit Arguments.
Module SourcePromiseGeneration.
Module S:=SourcePromiseState.
Module D:=SourceDiagnosticRecData.
Module B:=InductiveBlocks.
Definition text:=ScanTypes.bytes.
Definition overlayItems p ms cvs recCls:=rev(CachedBlockRecCheck.blockRecInfosBare p 0
 (map(fun q=>(fst q,majorNumIndices(nth(snd q)ms defaultMajor)))(combine cvs recCls))).
Definition targetRecPins p block:=S.lift(D.targetRecPins p block).
Local Open Scope promise_block_scope.
Definition genRecCheck mode fuel p nested params tbl rd ms cvs block : S.CheckCM (list (ConstantVal*(TargetMajor*list Expr))) :=
  targetRecPins p block ;;
  let ops:=SourcePromiseBlockOps.shared mode fuel in
  stream <- classStreamRecs ops (B.bs_recs p) ;;
  guard (0 <? B.blockK p) Invalid NoFormer(text("generated recursor: the block declares no family"%string)) ;;
  guard (negb (B.bs_large p && negb (blockLargeElimAllowed p (nested || existsb (fun m => negb (isSome (majorMember m))) ms)))) Invalid LargePropElimination(text("generated recursor: large eliminator on a block whose sort may be Prop (official: elim_only_at_universe_zero)"%string)) ;;
  let formerTys := map cv_type cvs in
  ms <- classesNfs ops p formerTys tbl ms ;;
  ctors <- classesCtors ops p formerTys rd ms 0 ms ;;
  guard (List.length (filter isMinor (readSlots rd)) =? fold_right Nat.add 0 (map (@List.length ClassCtor) ctors)) Invalid ParameterMismatch(text("generated recursor: the recursors' prefix has a minor premise for no constructor of a class (official: invalid recursor)"%string)) ;;
  tys <- resultMapM (classFormerTy cvs) ms ;;
  let g0 := mkClassGen (B.bs_nP p) params ms tys (readSlots rd) ctors (structElimLevel (B.bs_elim p) (B.bs_large p)) [] in
  pre <- unwrap Internal FormerTelescope(text("generated recursor: recursor prefix"%string)) (prefixBinders g0) ;;
  let g := genWithPrefix g0 pre in
  gens <- classRecTysOk ops g (B.blockK p) (B.bs_recs p) stream (readClasses rd) ;;
  let added := overlayItems p ms gens(readClasses rd)in
  S.flush ;;
  out <- classRecsRulesOk(SourcePromiseBlockViews.overlaid(SourcePromiseBlockOps.rule mode fuel)added)SourcePromiseGuardQueries.resolution
    (fun e=>SourcePromiseOverlayQueries.withOverlay bool added(SourcePromiseGuardQueries.resolution e)) g (classRecOf (readClasses rd) gens) gens (readClasses rd) ;;
  S.flush ;;ret out.


Theorem pins_same fe p block:S.Same fe(targetRecPins p block)(SourceDiagnosticGeneration.targetRecPins p block).
Proof. apply S.lift_same. Qed.
Ltac step:=apply S.bind_same;[|intro].
Theorem same mode fuel fe p nested params tbl rd ms cvs block:SourceIndexBelow.Below fe->
 S.Same fe(genRecCheck mode fuel p nested params tbl rd ms cvs block)
 (SourceDiagnosticGeneration.genRecCheck mode fuel fe p nested params tbl rd ms cvs block).
Proof.
 intro Below;unfold genRecCheck,SourceDiagnosticGeneration.genRecCheck.
 step;[apply pins_same|];step;[apply SourcePromiseRecTypes.stream;apply SourcePromiseBlockOps.shared_related|].
 do 2(step;[apply SourcePromiseBlockOps.guard_same|]).
 step;[apply SourcePromiseRecTargets.class_normals;apply SourcePromiseBlockOps.shared_related|].
 step;[apply SourcePromiseRecConstructors.all_ctors;apply SourcePromiseBlockOps.shared_related|].
 step;[apply SourcePromiseBlockOps.guard_same|].
 step;[apply SourcePromiseRecTargets.maps;intro;apply SourcePromiseRecTypes.former|].
 step;[apply SourcePromiseBlockOps.unwrap_same|].
 step;[apply SourcePromiseRecTypes.rec_types;apply SourcePromiseBlockOps.shared_related|].
 step;[apply S.flush_same|].
 step.
 - apply SourcePromiseRecRules.recursors.
   + intro;apply SourcePromiseGuardQueries.resolution_exact.
   + intro;rewrite SourcePromiseOverlayQueries.exact by exact Below;apply SourcePromiseGuardQueries.resolution_exact.
   + apply SourcePromiseBlockViews.rule_overlay;exact Below.
 - step;[apply S.flush_same|apply SourcePromiseBlockOps.ret_same].
Qed.
End SourcePromiseGeneration.
Print Assumptions SourcePromiseGeneration.same.
