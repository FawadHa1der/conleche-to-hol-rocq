(** The actual class reader chooses one concrete normal-form entry.
    This inversion keeps that entry without assuming constructor names
    are unique across nested instantiations in the table. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax BlockInstall BlockPositivity BlockRecursor BlockRecCheck ClassCtorFacts.
Import ListNotations.
Unset Implicit Arguments.
Module ClassCanonicalEntry.
Import BlockInstallation BlockPositivity BlockRecursors GeneratedRecursorCheck.
Theorem checked:forall ops env p tys rd ms c ca x,
  classCtorOf ops env p tys rd ms c ca=ret x->
  ctorVal x=fst ca /\ctorNumFields x=snd ca /\
  exists entry,In entry(majorNfs(nth c ms defaultMajor)) /\nfCtor entry=cv_name(ctorVal x) /\ctorWalked x=nfType entry.
Proof.
  intros ops env p tys rd ms c ca x run.
  destruct(ClassCtorFacts.classCtorOf_read _ _ _ _ _ _ _ _ _ run)
    as[entry[pos[ihs[fvs[tail[ks[tyd[inside[name[minor[opened[fields[agree[declared shape]]]]]]]]]]]]]].
  subst x;split;[reflexivity|split;[reflexivity|exists entry;split;[exact inside|split;[exact name|reflexivity]]]].
Qed.
Theorem restored:forall ops env p tys rd ms c ca x,
  classCtorOf ops env p tys rd ms c ca=ret x->forall fvs fields,
  targetPiDomsWith fvs(ctorWalked x)=Some fields->
  exists entry,In entry(majorNfs(nth c ms defaultMajor)) /\nfCtor entry=cv_name(ctorVal x) /\
    ctorWalked x=nfType entry /\targetPiDomsWith fvs(nfType entry)=Some fields.
Proof.
  intros ops env p tys rd ms c ca x run fvs fields opened.
  destruct(checked _ _ _ _ _ _ _ _ _ run)as[val[count[entry[inside[name equal]]]]].
  exists entry;split;[exact inside|split;[exact name|split;[exact equal|rewrite <-equal;exact opened]]].
Qed.
End ClassCanonicalEntry.
Print Assumptions ClassCanonicalEntry.restored.
