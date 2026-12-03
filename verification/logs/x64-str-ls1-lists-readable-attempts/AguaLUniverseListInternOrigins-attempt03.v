(** Every list view after interning is either an old view at the same
    handle or the newly supplied list. This is the missing converse to
    view extension needed to preserve upstream StoreDen.LsAll. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import X64Words AguaLArenaHandle AguaLArenaTable
 AguaLArenaUniverseListGraph AguaLArenaUniverseListRecord AguaLArenaUniverseListInternModel.
Import ListNotations X64Words AguaLArenaHandle AguaLArenaTable
 AguaLArenaUniverseListGraph AguaLArenaUniverseListRecord AguaLArenaUniverseListInternModel.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLUniverseListInternOrigins.
Definition RowsOrigins key(before after:universeListRows):=forall i value,
 nth_error(nodes after)i=Some value->nth_error(nodes before)i=Some value \/value=key.

Lemma rows_refl key rows:RowsOrigins key rows rows.
Proof. intros i value At;left;exact At. Qed.

Lemma rows_push key rows metadata handle:RowsOrigins key rows(push universeListEq rows key metadata handle).
Proof.
 idtac "checking rows_push".
 intros i value At;cbn[push nodes]in At.
 destruct(lt_dec i(List.length(nodes rows)))as[Before|After].
 - left;rewrite nth_error_app1 in At by exact Before;exact At.
 - right;rewrite nth_error_app2 in At by lia.
   destruct(i-List.length(nodes rows))%nat as[|j];[cbn[nth_error]in At;congruence|destruct j;discriminate].
Qed.

Theorem model_origins key metadata on persistent scratch:
 let '(_,persistent',scratch'):=universeListInternModel key metadata on persistent scratch in
 RowsOrigins key persistent persistent' /\RowsOrigins key scratch scratch'.
Proof.
 idtac "checking model_origins".
 unfold universeListInternModel;destruct(find universeListEq persistent key);[split;apply rows_refl|].
 destruct on;[destruct(find universeListEq scratch key)|];split;first[apply rows_refl|apply rows_push].
Qed.

Theorem view_origin graph key metadata:
 let '(_,persistent',scratch'):=universeListInternModel key metadata(universeListsOpen graph)
   (persistentUniverseLists graph)(scratchUniverseLists graph)in
 forall handle value,
 universeListView(UniverseListGraph persistent' scratch'(universeListsOpen graph))handle=Some value->
 universeListView graph handle=Some value \/value=key.
Proof.
 idtac "checking view_origin".
 Local Opaque U W universeListInternModel.
 destruct graph as[persistent scratch on];cbn[universeListsOpen persistentUniverseLists scratchUniverseLists].
 idtac "view_origin graph unpacked".
 pose proof(model_origins key metadata on persistent scratch)as Origins.
 destruct(universeListInternModel key metadata on persistent scratch)as[[result persistent']scratch'].
 idtac "view_origin model unpacked".
 destruct Origins as[P S];intros handle value View.
 unfold universeListView in *;cbn[universeListsOpen]in *.
 idtac "view_origin views unfolded".
 destruct(U handle<?hmodulus);[|discriminate].
 destruct((tier(@decode LevelsKind handle)=?0)||on);[|discriminate].
 destruct(isWide(@decode LevelsKind handle));[discriminate|].
 destruct(tag(@decode LevelsKind handle)=?0);[|discriminate].
 unfold universeListRowsAt in *;destruct(tier(@decode LevelsKind handle)=?0);
 cbn[persistentUniverseLists scratchUniverseLists]in *;[exact(P _ _ View)|exact(S _ _ View)].
Qed.
End AguaLUniverseListInternOrigins.
Print Assumptions AguaLUniverseListInternOrigins.model_origins.
Print Assumptions AguaLUniverseListInternOrigins.view_origin.
