(** The three original dense-prefix stores remain zero through every sparse
    clear; their write bounds come from the successful reset execution. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLBceState AguaLHeapWrites AguaLArenaMemory
 AguaLArenaMemoLayout AguaLArenaMemoClearFrame AguaLFrontResetCode.
Import ListNotations X64Words AguaL AguaLBceState AguaLHeapWrites AguaLArenaMemory
 AguaLArenaMemoLayout AguaLArenaMemoClearFrame AguaLFrontResetCode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontResetCounters.
Lemma reset_prefix_zero m i:In i[W 70;W 71;W 72]->
 bound i(words m(tier0 1))=true->readWord(frontResetPrefix m)(tier0 1)i=W 0.
Proof.
 intros[<-|[<-|[<-|Impossible]]]Bound;try contradiction;
 unfold frontResetPrefix;repeat rewrite read_word_set64_index by discriminate;
 rewrite read_word_set64,tierEq_self,X64Words.eqb_refl;
 unfold bound in *;rewrite ?size_set64;rewrite Bound;reflexivity.
Qed.
Lemma reset_dense_zero m i:In i[W 70;W 71;W 72]->
 bound i(words m(tier0 1))=true->readWord(frontResetMemory m)(tier0 1)i=W 0.
Proof.
 intros Member Bound;unfold frontResetMemory,frontResetLevels,frontResetNames.
 rewrite !memo_clear_other_control;try(apply reset_prefix_zero;assumption);
 destruct Member as[<-|[<-|[<-|Impossible]]];try contradiction;discriminate.
Qed.
End AguaLFrontResetCounters.
Print Assumptions AguaLFrontResetCounters.reset_dense_zero.
