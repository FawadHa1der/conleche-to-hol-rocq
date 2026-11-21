(** Global record-ready results are the actual true counter replies.
    Multiplicity is preserved by selecting an individual counter history. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import SourceSchedulerGlobalProjection SourceInstallPublicationLedger.
Import ListNotations.
Unset Implicit Arguments.
Module SourceSchedulerReadyRecords.
Fixpoint ready(receipts:list(nat*(nat*bool))):list nat:=match receipts with
 |[]=>[]|(key,(_,true))::rest=>key::ready rest|_::rest=>ready rest end.
Fixpoint count(receipts:list(nat*bool)):=match receipts with
 |[]=>0|(_,true)::rest=>S(count rest)|_::rest=>count rest end.
Lemma zero receipts:(forall position index,nth_error receipts position<>Some(index,true))->count receipts=0.
Proof.
 induction receipts as[|[index flag]rest IH];intro Absent;[reflexivity|].
 destruct flag;cbn[count].
 - exfalso;exact(Absent 0 index eq_refl).
 - apply IH;intros position value;exact(Absent(S position)value).
Qed.
Theorem once receipts:(forall first second i j,nth_error receipts first=Some(i,true)->
 nth_error receipts second=Some(j,true)->first=second)->count receipts<=1.
Proof.
 induction receipts as[|[index flag]rest IH];intro Unique;[cbn[count];lia|].
 destruct flag;cbn[count].
 - assert(Empty:count rest=0).
   {apply zero;intros position value At;pose proof(Unique 0(S position)index value eq_refl At);lia. }
   rewrite Empty;lia.
 - apply IH;intros first second i j First Second.
   pose proof(Unique(S first)(S second)i j First Second);lia.
Qed.
Theorem selected_count key receipts:SourceInstallPublicationLedger.occurrences key(ready receipts)=count(SourceSchedulerGlobalProjection.selected _ key receipts).
Proof.
 induction receipts as[|[index[slot flag]]rest IH];[reflexivity|].
 destruct flag;cbn[ready SourceInstallPublicationLedger.occurrences SourceSchedulerGlobalProjection.selected].
 - rewrite(Nat.eqb_sym index key);destruct(key=?index);cbn[count];[f_equal;exact IH|exact IH].
 - destruct(key=?index);cbn[count];exact IH.
Qed.
Theorem bounded n receipts:Forall(fun receipt=>fst receipt<n)receipts->Forall(fun key=>key<n)(ready receipts).
Proof.
 intro All;induction All as[|[key[index flag]]rest Bound All IH];[constructor|].
 destruct flag;cbn[ready];[constructor;assumption|exact IH].
Qed.
End SourceSchedulerReadyRecords.
Print Assumptions SourceSchedulerReadyRecords.selected_count.
