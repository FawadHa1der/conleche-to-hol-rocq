(** Actual base hits for every installed name in a successful prefix.
    Neither base coverage nor global duplicate freedom is assumed. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax SourceDeferredBase SourceRecordInstall CachedInstallDriver SourceSkelCounters
 SourceInstallSkel SourcePredictionAssembly SourcePredictionCoverage SourcePredictionCounters SourcePredictionUnique
 SourcePredictionLookup SourcePredictionEntries SourcePredictionFirstPosition.
Import ListNotations.
Unset Implicit Arguments.
Module SourcePredictionAcceptedLookup.
Import SourcePredictionLookup SourcePredictionEntries SourcePredictionFirstPosition.
Theorem prefix mode fuel pins before after out hash parts c n pos:0<parts->
 CachedInstallDriver.install(SourceRecordInstall.immediate mode fuel pins)before CachedInstallDriver.initial=inr out->
 nth_error(recordSlots before 0)c=Some(n,pos)->
 SourceDeferredBase.baseGet hash(SourcePredictionLookup.actual(before++after)hash parts)n=Some(c,pos).
Proof.
 intros Parts Run Entry;rewrite(actual_lookup _ _ _ Parts),(SourcePredictionEntries.actual _ _ _ Parts),record_append,lookup_append.
 assert(Unique:NoDup(map fst(recordSlots before 0))).
 {rewrite record_names;exact(SourcePredictionUnique.accepted mode fuel pins before out Run). }
 rewrite(distinct(recordSlots before 0)Unique 0 c n pos Entry);reflexivity.
Qed.
Theorem record mode fuel pins before d after out hash parts j n:0<parts->
 CachedInstallDriver.install(SourceRecordInstall.immediate mode fuel pins)(before++[d])CachedInstallDriver.initial=inr out->
 nth_error(SourceInstallSkel.predictSlots d)j=Some n->
 SourceDeferredBase.baseGet hash(SourcePredictionLookup.actual(before++d::after)hash parts)n=
 Some(SourceSkelCounters.predictedEnd before 0+j,(length before,j)).
Proof.
 intros Parts Run Name.
 replace(before++d::after)with((before++[d])++after)by(rewrite<-app_assoc;reflexivity).
 apply(prefix mode fuel pins(before++[d])after out hash parts _ n(length before,j)Parts Run).
 assert(At:nth_error(before++[d])(length before)=Some d)by(rewrite nth_error_app2 by lia;rewrite Nat.sub_diag;reflexivity).
 assert(Bound:j<length(SourceInstallSkel.predictSlots d))by(apply nth_error_Some;rewrite Name;discriminate).
 pose proof(record_at(before++[d])0(length before)d j At Bound)as Entry.
 rewrite firstn_app,firstn_all,Nat.sub_diag in Entry;cbn[firstn]in Entry;rewrite app_nil_r,Name in Entry.
 rewrite SourcePredictionCounters.end_spec;exact Entry.
Qed.
End SourcePredictionAcceptedLookup.
Print Assumptions SourcePredictionAcceptedLookup.prefix.
Print Assumptions SourcePredictionAcceptedLookup.record.
