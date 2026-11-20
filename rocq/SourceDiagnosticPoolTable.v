(** Merging actual worker rows preserves their indexed rich result. This
    supplies collection coherence, allowing missing unreachable slots but
    never replacing or reconstructing a worker diagnostic. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import CachedPending CachedPoolResults ExportRoundsSet SourceDiagnosticFailure
 SourceDiagnosticPoolResults SourceDiagnosticPoolCoherence SourceDiagnosticPoolRows.
Import ListNotations.
Unset Implicit Arguments.
Module SourceDiagnosticPoolTable.
Module F:=SourceDiagnosticFailure.
Module R:=SourceDiagnosticPoolResults.
Section Table.
Variables(core:SourceIndex.SourceIndex.Indexed->SourceDiagnosticCore.SourceDiagnosticCore.CoreFns)
 (fe:SourceIndex.SourceIndex.Indexed)(pcs:list CachedPending.Pending).
Definition Good(tab:list(option(F.Result nat))):Prop:=forall k value,nth_error tab k=Some(Some value)->
 exists pc,nth_error pcs k=Some pc /\ value=R.worker core fe k pc.
Theorem put tab pair:Good tab->SourceDiagnosticPoolRows.Row core fe pcs pair->
 Good(CachedPoolResults.put(F.Result nat)tab pair).
Proof.
 intros Earlier Row k value Found;destruct pair as[j result];unfold CachedPoolResults.put in Found;cbn[fst snd]in Found.
 rewrite ExportRoundsSet.lookup in Found;destruct(k=?j)eqn:Equal;[apply Nat.eqb_eq in Equal;subst k|eapply Earlier;exact Found].
 destruct(j<?length tab);[|discriminate];inversion Found;subst value;exact Row.
Qed.
Theorem rows rs:Forall(SourceDiagnosticPoolRows.Row core fe pcs)rs->forall tab,Good tab->
 Good(fold_left(CachedPoolResults.put(F.Result nat))rs tab).
Proof. intro All;induction All;intros tab Earlier;cbn[fold_left];[exact Earlier|apply IHAll;apply put;assumption]. Qed.
Theorem merge groups:Forall(Forall(SourceDiagnosticPoolRows.Row core fe pcs))groups->forall tab,Good tab->
 Good(CachedPoolResults.merge(F.Result nat)tab groups).
Proof. intro All;induction All;intros tab Earlier;cbn[CachedPoolResults.merge];[exact Earlier|apply IHAll;apply rows;assumption]. Qed.
Lemma empty_lookup n:forall k value,nth_error(repeat(@None(F.Result nat))n)k<>Some(Some value).
Proof. induction n;intros[|k]value;cbn[repeat nth_error];try discriminate;apply IHn. Qed.
Theorem empty n:Good(repeat None n).
Proof. intros k value Found;exfalso;exact(empty_lookup n k value Found). Qed.
Lemma suffix_sound remaining tab j:
 (forall k pc value,nth_error remaining k=Some pc->nth_error tab k=Some(Some value)->value=R.worker core fe(j+k)pc)->
 SourceDiagnosticPoolCoherence.Sound core fe remaining tab j.
Proof.
 revert tab j;induction remaining as[|pc rest IH];intros tab j Lookup;[exact I|].
 destruct tab as[|[value|]tail];[exact I| |].
 - split.
   + specialize(Lookup 0 pc value eq_refl eq_refl);rewrite Nat.add_0_r in Lookup;exact Lookup.
   + apply IH;intros k item result At Value.
     replace(S j+k)with(j+S k)by lia;exact(Lookup(S k)item result At Value).
 - apply IH;intros k item result At Value.
   replace(S j+k)with(j+S k)by lia;exact(Lookup(S k)item result At Value).
Qed.
Theorem sound tab:Good tab->SourceDiagnosticPoolCoherence.Sound core fe pcs tab 0.
Proof.
 intro Coherent;apply suffix_sound;intros k pc value At Value.
 destruct(Coherent k value Value)as[actual[Actual Computed]];rewrite At in Actual;inversion Actual;subst actual;exact Computed.
Qed.
End Table.
End SourceDiagnosticPoolTable.
Print Assumptions SourceDiagnosticPoolTable.merge.
Print Assumptions SourceDiagnosticPoolTable.sound.
