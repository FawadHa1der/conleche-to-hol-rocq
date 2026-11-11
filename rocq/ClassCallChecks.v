(** Invert the actual accepted class constructor at a recursive field.
    The source checking openers and depth are retained explicitly; later
    rule openers may have a different depth and are not substituted into
    the operational checks by an unproved monotonicity principle. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockParts BlockInstall BlockPositivity BlockRecursor BlockRecCheck
  ClassCtorFacts ClassFieldFacts OpenSyntaxFacts.
Import ListNotations.
Unset Implicit Arguments.
Module ClassCallChecks.
Import BlockInstallation BlockPositivity BlockRecursors GeneratedRecursorCheck.
Theorem selected:forall ops env p tys rd ms c ca x,
  classCtorOf ops env p tys rd ms c ca=ret x->forall i t count,
  nth_error(ctorKinds x)i=Some(FieldRecursive t count)->
  exists checkFvs checkTail tele major,
    openPisAtFvars(ctorNumFields x)(ctorWalked x)(InductiveBlocks.bs_nP p+InductiveBlocks.blockK p)=Some(checkFvs,checkTail) /\
    InductiveBlocks.stripPis count(fvarTypeD(nth i checkFvs defaultExpr))=Some(tele,major) /\
    length tele=count /\classLeafAt(nth t ms defaultMajor)major=true /\
    classNodesAgree ops env p tys(nth t ms defaultMajor)tele major checkFvs i
      (filter(fun entry=>Name_eqb(nfCtor entry)(cv_name(ctorVal x)))(majorNfs(nth c ms defaultMajor)))=ret tt.
Proof.
  intros ops env p tys rd ms c ca x run i t count kind.
  destruct(ClassCtorFacts.classCtorOf_read _ _ _ _ _ _ _ _ _ run)
    as[e0[pos[ihs[fvs[tail[ks[tyd[inside[name[minor[opened[fields[agree[declared shape]]]]]]]]]]]]]].
  subst x;cbn[ctorKinds]in kind.
  destruct(ClassFieldFacts.classFieldsAgree_rows _ _ _ _ _ _ _ _ _ agree i t count kind)
    as[tele[major[strip[leaf same]]]].
  rewrite Nat.add_0_l in strip,same.
  exists fvs,tail,tele,major;split;[exact opened|split;[exact strip|split]].
  - exact(proj1(InductiveBlocks.stripPis_rebuild _ _ _ _ strip)).
  - split;assumption.
Qed.
Theorem entry:forall ops env p tys rd ms c ca x,
  classCtorOf ops env p tys rd ms c ca=ret x->forall i t count,
  nth_error(ctorKinds x)i=Some(FieldRecursive t count)->forall entry,
  In entry(majorNfs(nth c ms defaultMajor))->nfCtor entry=cv_name(ctorVal x)->
  exists checkFvs checkTail tele major fields field,
    openPisAtFvars(ctorNumFields x)(ctorWalked x)(InductiveBlocks.bs_nP p+InductiveBlocks.blockK p)=Some(checkFvs,checkTail) /\
    InductiveBlocks.stripPis count(fvarTypeD(nth i checkFvs defaultExpr))=Some(tele,major) /\
    length tele=count /\classLeafAt(nth t ms defaultMajor)major=true /\
    targetPiDomsWith checkFvs(nfType entry)=Some fields /\nth_error fields i=Some field /\
    targetK53 ops env p tys(nth t ms defaultMajor)tele major field=ret true.
Proof.
  intros ops env p tys rd ms c ca x run i t count kind entry inside name.
  destruct(selected _ _ _ _ _ _ _ _ _ run i t count kind)as[fvs[tail[tele[major[opened[strip[size[leaf agree]]]]]]]].
  assert(member:In entry(filter(fun entry=>Name_eqb(nfCtor entry)(cv_name(ctorVal x)))(majorNfs(nth c ms defaultMajor)))).
  { apply filter_In;split;[exact inside|apply Name_eqb_eq;exact name]. }
  destruct(ClassFieldFacts.classNodesAgree_rows _ _ _ _ _ _ _ _ _ _ agree entry member)as[fields[field[restored[found accepted]]]].
  exists fvs,tail,tele,major,fields,field;repeat split;assumption.
Qed.
End ClassCallChecks.
Print Assumptions ClassCallChecks.entry.
