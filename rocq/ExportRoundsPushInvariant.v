(** Appending or fusing a run preserves the source RunsOK invariant. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import ExportRoundsRuns ExportRoundsRunInvariant ExportRoundsPushRun.
Import ListNotations ExportRoundsRuns ExportRoundsRunInvariant ExportRoundsPushRun.
Unset Implicit Arguments.
Module ExportRoundsPushInvariant.
Lemma separated_prefix rs tail:Separated(rs++tail)->Separated rs.
Proof.
 induction rs as[|r rs IH];intro Sep;[exact I|];destruct Sep as[All Rest];split;[apply Forall_app in All;exact(proj1 All)|apply IH;exact Rest].
Qed.
Lemma before_last rs y:Separated(rs++[y])->forall r,In r rs->ending r<=first y.
Proof.
 induction rs as[|r rs IH];intros Sep x Inside;[contradiction|];destruct Sep as[All Rest];destruct Inside as[<-|Inside].
 - apply Forall_app in All as[_ Last];inversion Last;assumption.
 - apply IH;assumption.
Qed.
Theorem prefix_bound rs y bound size:RunsOK(rs++[y])bound size->RunsOK rs(first y)size.
Proof.
 intros[Separate All];split;[eapply separated_prefix;exact Separate|].
 apply Forall_app in All as[Prefix Last];rewrite Forall_forall in *;intros r Inside.
 pose proof(Prefix r Inside)as Range;pose proof(before_last rs y Separate r Inside)as Before.
 unfold ExportRoundsRunInvariant.Range in *;lia.
Qed.
Theorem push rs bound size x:RunsOK rs bound size->bound<=first x->first x<=ending x->size<=rankStart x->
 RunsOK(pushRun rs x)(ending x)(rankStart x+(ending x-first x)).
Proof.
 induction rs using rev_ind;intros OK Before X Size.
 - change(RunsOK([]++[x])(ending x)(rankStart x+(ending x-first x))).
   eapply snoc;[exact OK|exact Before|exact X|lia|lia|lia|lia].
 - rewrite push_snoc;destruct(continues x0 x)eqn:Merge.
   + unfold continues in Merge;apply Bool.andb_true_iff in Merge as[Join Offset];apply Nat.eqb_eq in Join,Offset.
     pose proof(prefix_bound rs x0 bound size OK)as Prefix.
     destruct OK as[Separate All];apply Forall_app in All as[_ Last];inversion Last as[|? ? YRange];subst.
     unfold Range in YRange;unfold fused.
     eapply snoc;[exact Prefix| | | | | | ];cbn[first ending rankStart];lia.
   + eapply snoc;[exact OK|exact Before|exact X|lia|lia|lia|lia].
Qed.
End ExportRoundsPushInvariant.
Print Assumptions ExportRoundsPushInvariant.push.
