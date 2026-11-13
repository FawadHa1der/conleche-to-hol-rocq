(** Actual pass/class checks supply all syntax for a generated recursive
    call at any matching node entry. Both table bounds and checking opener
    counts are derived; the selected restoration and ihParts runs are built. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockParts BlockInstall BlockPositivity BlockRecursor BlockRecCheck BlockTail CoreKnot
  CachedBlockStatic OpenSyntaxFacts ClassCallChecks ClassCanonicalEntry CallOpenerTransport CallEntryTransfer
  ClassCallWalk SourcePassTableScope PassClassOpeners.
Import ListNotations.
Unset Implicit Arguments.
Module SourceClassCallSyntax.
Import BlockInstallation BlockPositivity BlockRecursors GeneratedRecursorCheck UniformBlockInstall.
Section Syntax.
Variables(mode:CheckMode)(fuel:nat)(env:Env)(raw:InductiveBlocks.BlockShape)(rec:bool)(q:BlockPass).
Hypothesis static:CachedBlockStatic.Holds env.
Hypothesis passed:checkBlockPass(CoreKnot.opsAt mode fuel)env raw rec=ret q.
Variables(envC:Env)(tys:list Expr)(ms:list TargetMajor).
Hypothesis classes:classesNfs(CoreKnot.opsAt mode fuel)envC(passShape q)tys(passTable q)(passClasses q)=ret ms.
Local Abbreviation ops:=(CoreKnot.opsAt mode fuel).
Local Abbreviation p:=(passShape q).
Theorem opened_entry_at:forall rd c ca x,classCtorOf ops envC p tys rd ms c ca=ret x->
  forall i t count,nth_error(ctorKinds x)i=Some(FieldRecursive t count)->
  forall entry,In entry(majorNfs(nth c ms defaultMajor))->nfCtor entry=cv_name(ctorVal x)->
  forall depth fvs tail,openPisAtFvars(ctorNumFields x)(ctorDeclared x)depth=Some(fvs,tail)->
  exists fields,targetPiDomsWith fvs(nfType entry)=Some fields.
Proof.
  intros rd c ca x checked i t count recursive entry inside name depth fvs tail opened.
  destruct(ClassCallChecks.entry _ _ _ _ _ _ _ _ _ checked i t count recursive entry inside name)
    as[oldvs[oldtail[tele[major[oldfields[oldfield[oldopened[strip[size[leaf[restored[selected accepted]]]]]]]]]]]].
  destruct(OpenSyntaxFacts.openPisAtFvars_vars _ _ _ _ _ oldopened)as[oldCount oldVars].
  destruct(OpenSyntaxFacts.openPisAtFvars_vars _ _ _ _ _ opened)as[newCount newVars].
  destruct(CallOpenerTransport.domains(nfType entry)(InductiveBlocks.bs_nP p+InductiveBlocks.blockK p)depth oldvs fvs oldfields
    (SourcePassTableScope.class_range_at mode fuel env raw rec q static passed envC tys ms classes c entry inside)
    oldVars newVars ltac:(lia)restored)as[fields[run tied]];exists fields;exact run.
Qed.
Theorem checked_at:forall rd c ca x,classCtorOf ops envC p tys rd ms c ca=ret x->
  forall i t count,nth_error(ctorKinds x)i=Some(FieldRecursive t count)->
  forall entry,In entry(majorNfs(nth c ms defaultMajor))->nfCtor entry=cv_name(ctorVal x)->
  forall depth fvs tail canonicalFields,
  openPisAtFvars(ctorNumFields x)(ctorDeclared x)depth=Some(fvs,tail)->
  targetPiDomsWith fvs(ctorWalked x)=Some canonicalFields->
  forall g D vs indices,nth t(genClasses g)defaultMajor=nth t ms defaultMajor->
  ihParts g t count(nth i canonicalFields defaultExpr)D=Some(vs,indices)->
  exists tele major fields field vs' indices',
    length tele=count /\classLeafAt(nth t ms defaultMajor)major=true /\targetPiDomsWith fvs(nfType entry)=Some fields /\nth_error fields i=Some field /\
    targetK53 ops envC p tys(nth t ms defaultMajor)tele major(nth i canonicalFields defaultExpr)=ret true /\
    targetK53 ops envC p tys(nth t ms defaultMajor)tele major field=ret true /\
    ihParts g t count field D=Some(vs',indices') /\length vs=length vs' /\
    map eraseFVarTys(map fvarTypeD vs)=map eraseFVarTys(map fvarTypeD vs') /\
    map eraseFVarTys indices=map eraseFVarTys indices'.
Proof.
  intros rd c ca x checked i t count recursive entry inside name depth fvs tail canonicalFields opened restored g D vs indices classTie parts.
  destruct(ClassCanonicalEntry.restored _ _ _ _ _ _ _ _ _ checked fvs canonicalFields restored)
    as[canonical[canonicalIn[canonicalName[canonicalEq canonicalRun]]]].
  destruct(opened_entry_at rd c ca x checked i t count recursive entry inside name depth fvs tail opened)as[fields fieldRun].
  destruct(ClassCallWalk.checked _ _ _ _ _ _ _ _ _ checked i t count recursive
    (PassClassOpeners.checked_at _ _ _ _ _ passed envC tys ms classes t)depth fvs tail opened)
    as[tele[major[size[leaf accepted]]]].
  destruct(accepted canonical canonicalFields canonicalIn canonicalName
    (SourcePassTableScope.class_range_at mode fuel env raw rec q static passed envC tys ms classes c canonical canonicalIn)canonicalRun)
    as[head[headSelected headAccepted]].
  destruct(accepted entry fields inside name
    (SourcePassTableScope.class_range_at mode fuel env raw rec q static passed envC tys ms classes c entry inside)fieldRun)
    as[field[selected fieldAccepted]].
  pose proof headAccepted as canonicalAccepted;rewrite(nth_error_nth _ _ defaultExpr headSelected).
  rewrite(nth_error_nth _ _ defaultExpr headSelected)in parts;rewrite <-size in parts.
  destruct(CallEntryTransfer.checked _ _ _ _ _ _ _ _ _ headAccepted fieldAccepted g t D vs indices classTie parts)
    as[vs'[indices'[next[lengths[domains indexes]]]]].
  exists tele,major,fields,field,vs',indices';rewrite size in next.
  repeat split;assumption.
Qed.
End Syntax.
Definition opened_entry:=fun mode fuel env raw rec q static passed tys ms classes=>
  opened_entry_at mode fuel env raw rec q static passed(passEnv q)tys ms classes.
Definition checked:=fun mode fuel env raw rec q static passed tys ms classes=>
  checked_at mode fuel env raw rec q static passed(passEnv q)tys ms classes.
End SourceClassCallSyntax.
Print Assumptions SourceClassCallSyntax.checked.
