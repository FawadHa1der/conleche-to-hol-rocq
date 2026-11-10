(** Generated class former reads use the index without changing cache
    state, including outside universe instantiation and lookup errors. *)
From ConLeche Require Import Syntax BlockParts BlockInstall BlockPositivity BlockRecursor BlockRecCheck SourceIndex
  CachedState CachedBlockRecCheck CachedPureEffects CachedClassReadEffects.
Unset Implicit Arguments.
Module CachedClassFormerEffects.
Import BlockInstallation BlockRecursors GeneratedRecursorCheck CachedState CachedPureEffects.
Module K:=CachedBlockRecCheck.
Theorem former:forall env cvs m,Pure(K.classFormerTy(SourceIndex.make env)cvs m)(classFormerTy env cvs m).
Proof.
  intros;unfold K.classFormerTy,classFormerTy;destruct(majorMember m);[apply returns|].
  rewrite SourceIndex.make_find;destruct(Env_find env(majorInd m))as[ci|];[destruct ci|];try apply lifts;apply returns.
Qed.
Theorem formers:forall env cvs ms,
  Pure(K.resultMapM(K.classFormerTy(SourceIndex.make env)cvs)ms)(resultMapM(classFormerTy env cvs)ms).
Proof. intros;apply CachedClassReadEffects.maps;intro;apply former. Qed.
End CachedClassFormerEffects.
Print Assumptions CachedClassFormerEffects.formers.
