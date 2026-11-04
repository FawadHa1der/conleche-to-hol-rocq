(** The complete cached inductive tail specializes to the pure source
    tail: index sorts, constructor push, generated recursors and tables. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax BlockParts BlockInstall BlockPositivity BlockRecursor BlockRecCheck BlockTail
  SourceIndex CachedState CachedBlockOps CachedBlockInstall CachedBlockRecCheck CachedBlockTail CachedBlockDriver
  CachedBlockErasure CachedMappedErasure CachedBlockConstructorErasure CachedGenRecErasure CachedStoredBlockErasure.
Import ListNotations.
Unset Implicit Arguments.
Module CachedBlockTailErasure.
Import BlockInstallation CachedState CachedBlockErasure CachedMappedErasure.
Module P:=UniformBlockInstall.
Module K:=CachedBlockTail.
Module D:=CachedBlockDriver.
Definition index(q:P.BlockPass):K.Pass:=K.mkPass(SourceIndex.make(P.passEnv q))
  (P.passFormers q)(P.passShape q)(P.passCtors q)(P.passSorts q)(P.passKinds q)(P.passNormals q)
  (P.passParams q)(P.passReading q)(P.passClasses q)(P.passTable q).
Theorem tail:forall o block q,Mapped SourceIndex.make
  (D.tail(CachedGenRecErasure.shadow o)block(index q))(P.checkBlockTail o block q).
Proof.
  intros;unfold D.tail,P.checkBlockTail,index;
    cbn[K.passShape K.passEnv K.passFormers K.passCtors K.passKinds K.passParams K.passTable K.passReading K.passClasses K.passSorts
      CachedGenRecErasure.shadow CachedBlockRecCheck.opsAt CachedBlockRecCheck.flush].
  apply left;[apply CachedBlockConstructorErasure.indices|intro].
  rewrite CachedBlockInstall.constructors_make;apply before_flush.
  apply left;[apply CachedGenRecErasure.generated|intro out].
  rewrite CachedStoredBlockErasure.recursors;apply CachedStoredBlockErasure.tables.
Qed.
End CachedBlockTailErasure.
Print Assumptions CachedBlockTailErasure.tail.
