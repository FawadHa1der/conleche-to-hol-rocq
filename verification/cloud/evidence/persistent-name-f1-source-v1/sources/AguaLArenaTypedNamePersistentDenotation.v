(** Source-only F1 companion: concrete persistent operations retain the
    finite-fuel and canonical meanings of OLD LIVE handles. The input rank
    supplies child liveness. Canonical transport uses the actual incremented
    node count and the original rank bound, not equality of canonical fuels.
    No final-store denotation or recursive-call correctness is a premise. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaLArenaHandle
 AguaLArenaTypedNameLevelStore AguaLArenaTypedNameProjection
 AguaLArenaTypedNameDenotation AguaLArenaTypedNameRank
 AguaLArenaTypedNameOperations AguaLArenaTypedNamePersistentOps.
Import ListNotations X64Words AguaLArenaHandle
 AguaLArenaTypedNameLevelStore AguaLArenaTypedNameProjection
 AguaLArenaTypedNameDenotation AguaLArenaTypedNameRank
 AguaLArenaTypedNameOperations AguaLArenaTypedNamePersistentOps.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaTypedNamePersistentDenotation.

Theorem n_persistent_append_denote_aux_old hashes st rank v :
 NRankAt st rank -> forall fuel h,NLive st h ->
 nDenoteAux(nPersistentAppend hashes st v)fuel h=nDenoteAux st fuel h.
Proof.
 intro Ranked;induction fuel as[|fuel IH];intros h Live;[reflexivity|].
 destruct Live as[old View].
 cbn[nDenoteAux];rewrite View,(n_persistent_append_view_mono hashes st v h old View).
 destruct old as[|parent bytes|parent number];[reflexivity| |].
 - rewrite(IH parent(proj1(n_rank_children st rank Ranked h(NString parent bytes)
    View parent(or_introl eq_refl))));reflexivity.
 - rewrite(IH parent(proj1(n_rank_children st rank Ranked h(NNumber parent number)
    View parent(or_introl eq_refl))));reflexivity.
Qed.

Theorem n_persistent_append_denote_old hashes st rank v h :
 NRankAt st rank -> NLive st h ->
 nDenote(nPersistentAppend hashes st v)h=nDenote st h.
Proof.
 intros Ranked Live;unfold nDenote at 1.
 rewrite(n_persistent_append_denote_aux_old hashes st rank v Ranked
  (Datatypes.S(nNodeCount(nPersistentAppend hashes st v)))h Live).
 apply(n_denote_aux_rank_canonical st rank h
  (Datatypes.S(nNodeCount(nPersistentAppend hashes st v)))Ranked Live).
 rewrite n_persistent_append_node_count.
 pose proof(n_rank_below_node_count st rank h Ranked Live);lia.
Qed.

Theorem n_persistent_checked_denote_aux_old hashes st rank v result after :
 NRankAt st rank -> nPersistentInternChecked hashes st v=Some(result,after) ->
 forall fuel h,NLive st h -> nDenoteAux after fuel h=nDenoteAux st fuel h.
Proof.
 intros Ranked Checked;unfold nPersistentInternChecked in Checked.
 destruct(nTableFind(nPers st)v)as[found|]eqn:Find.
 - injection Checked as Handle Store;subst after;intros fuel h Live;reflexivity.
 - destruct(Z.of_nat(nTableSizeOf(nPers st)v)<?nameIndexCap);[|discriminate].
   injection Checked as Handle Store;subst after.
   exact(n_persistent_append_denote_aux_old hashes st rank v Ranked).
Qed.

Theorem n_persistent_checked_denote_old hashes st rank v result after :
 NRankAt st rank -> nPersistentInternChecked hashes st v=Some(result,after) ->
 forall h,NLive st h -> nDenote after h=nDenote st h.
Proof.
 intros Ranked Checked;unfold nPersistentInternChecked in Checked.
 destruct(nTableFind(nPers st)v)as[found|]eqn:Find.
 - injection Checked as Handle Store;subst after;intros h Live;reflexivity.
 - destruct(Z.of_nat(nTableSizeOf(nPers st)v)<?nameIndexCap);[|discriminate].
   injection Checked as Handle Store;subst after.
   intros h Live;exact(n_persistent_append_denote_old hashes st rank v h Ranked Live).
Qed.

Theorem n_persistent_checked_rank_old hashes st rank v result after h :
 nPersistentInternChecked hashes st v=Some(result,after) -> NLive st h ->
 nPersistentInternRank st rank v h=rank h.
Proof.
 intros Checked Live;unfold nPersistentInternRank.
 destruct(nTableFind(nPers st)v);[reflexivity|].
 exact(n_persistent_rank_old st rank h Live).
Qed.

End AguaLArenaTypedNamePersistentDenotation.
Print Assumptions AguaLArenaTypedNamePersistentDenotation.n_persistent_append_denote_aux_old.
Print Assumptions AguaLArenaTypedNamePersistentDenotation.n_persistent_append_denote_old.
Print Assumptions AguaLArenaTypedNamePersistentDenotation.n_persistent_checked_denote_aux_old.
Print Assumptions AguaLArenaTypedNamePersistentDenotation.n_persistent_checked_denote_old.
Print Assumptions AguaLArenaTypedNamePersistentDenotation.n_persistent_checked_rank_old.
