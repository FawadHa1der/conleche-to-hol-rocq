(** Actual class-constructor acceptance at its checking depth supplies
    K53 for every matching recorded entry at the generated rule depth.
    A real generated ihParts run can then be transferred to any such
    node entry with equal erased argument domains and indices. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockParts BlockInstall BlockPositivity BlockRecursor BlockRecCheck OpenSyntaxFacts
  ClassFieldFacts ClassCallChecks CallDepthMove CallOpenerTransport CallEntryTransfer.
Import ListNotations.
Unset Implicit Arguments.
Module ClassCallWalk.
Import BlockInstallation BlockPositivity BlockRecursors GeneratedRecursorCheck.
Theorem checked:forall ops env p tys rd ms c ca x,
  classCtorOf ops env p tys rd ms c ca=ret x->forall i t count,
  nth_error(ctorKinds x)i=Some(FieldRecursive t count)->
  length(majorOpeners(nth t ms defaultMajor))<=InductiveBlocks.bs_nP p+InductiveBlocks.blockK p->
  forall depth fvs tail,openPisAtFvars(ctorNumFields x)(ctorDeclared x)depth=Some(fvs,tail)->
  exists tele major,length tele=count /\classLeafAt(nth t ms defaultMajor)major=true /\
    forall entry fields,In entry(majorNfs(nth c ms defaultMajor))->nfCtor entry=cv_name(ctorVal x)->
    fvarRange(nfType entry)<=InductiveBlocks.bs_nP p+InductiveBlocks.blockK p->
    targetPiDomsWith fvs(nfType entry)=Some fields->
    exists field,nth_error fields i=Some field /\
      targetK53 ops env p tys(nth t ms defaultMajor)tele major field=ret true.
Proof.
  intros ops env p tys rd ms c ca x run i t count recursive params depth fvs tail opened.
  destruct(ClassCallChecks.selected _ _ _ _ _ _ _ _ _ run i t count recursive)
    as[oldvs[oldtail[oldtele[oldmajor[oldopened[strip[size[leaf agree]]]]]]]].
  set(cut:=InductiveBlocks.bs_nP p+InductiveBlocks.blockK p).
  exists(map(CallDepthMove.move cut depth)oldtele),(CallDepthMove.move cut depth oldmajor);split;[rewrite length_map;exact size|].
  split.
  - unfold classLeafAt in *;rewrite CallDepthMove.head;destruct(getAppFn oldmajor);try discriminate;exact leaf.
  -
  intros entry fields inside name scope generated.
  assert(member:In entry(filter(fun e=>Name_eqb(nfCtor e)(cv_name(ctorVal x)))(majorNfs(nth c ms defaultMajor)))).
  { apply filter_In;split;[exact inside|apply Name_eqb_eq;exact name]. }
  destruct(ClassFieldFacts.classNodesAgree_rows _ _ _ _ _ _ _ _ _ _ agree entry member)
    as[checkedFields[checkedField[restored[selected accepted]]]].
  destruct(OpenSyntaxFacts.openPisAtFvars_vars _ _ _ _ _ oldopened)as[oldsize oldvars].
  destruct(OpenSyntaxFacts.openPisAtFvars_vars _ _ _ _ _ opened)as[newsize newvars].
  eapply CallOpenerTransport.checked;[exact scope|exact oldvars|exact newvars|lia|exact params|exact restored|exact generated|exact selected|exact accepted].
Qed.
Theorem transfer:forall ops env p tys rd ms c ca x,
  classCtorOf ops env p tys rd ms c ca=ret x->forall i t count,
  nth_error(ctorKinds x)i=Some(FieldRecursive t count)->
  length(majorOpeners(nth t ms defaultMajor))<=InductiveBlocks.bs_nP p+InductiveBlocks.blockK p->
  forall depth fvs tail,openPisAtFvars(ctorNumFields x)(ctorDeclared x)depth=Some(fvs,tail)->
  forall canonical entry fields fields',
  In canonical(majorNfs(nth c ms defaultMajor))->nfCtor canonical=cv_name(ctorVal x)->
  In entry(majorNfs(nth c ms defaultMajor))->nfCtor entry=cv_name(ctorVal x)->
  fvarRange(nfType canonical)<=InductiveBlocks.bs_nP p+InductiveBlocks.blockK p->
  fvarRange(nfType entry)<=InductiveBlocks.bs_nP p+InductiveBlocks.blockK p->
  targetPiDomsWith fvs(nfType canonical)=Some fields->targetPiDomsWith fvs(nfType entry)=Some fields'->
  forall g D vs indices,nth t(genClasses g)defaultMajor=nth t ms defaultMajor->
  ihParts g t count(nth i fields defaultExpr)D=Some(vs,indices)->
  exists field vs' indices',nth_error fields' i=Some field /\ihParts g t count field D=Some(vs',indices') /\
    length vs=length vs' /\
    map eraseFVarTys(map fvarTypeD vs)=map eraseFVarTys(map fvarTypeD vs') /\
    map eraseFVarTys indices=map eraseFVarTys indices'.
Proof.
  intros ops env p tys rd ms c ca x run i t count recursive params depth fvs tail opened canonical entry fields fields'
    canonicalIn canonicalName entryIn entryName scope scope' generated generated' g D vs indices cls parts.
  destruct(checked _ _ _ _ _ _ _ _ _ run i t count recursive params depth fvs tail opened)
    as[tele[major[size[leaf checks]]]].
  destruct(checks canonical fields canonicalIn canonicalName scope generated)as[field[selected accepted]].
  destruct(checks entry fields' entryIn entryName scope' generated')as[field'[selected' accepted']].
  rewrite(nth_error_nth _ _ defaultExpr selected)in parts.
  rewrite <-size in parts.
  destruct(CallEntryTransfer.checked _ _ _ _ _ _ _ _ _ accepted accepted' g t D vs indices cls parts)
    as[vs'[indices'[parts'[lengths[domains indexes]]]]].
  exists field',vs',indices';rewrite size in parts';split;[exact selected'|split;[exact parts'|split;[exact lengths|split;assumption]]].
Qed.
End ClassCallWalk.
Print Assumptions ClassCallWalk.transfer.
