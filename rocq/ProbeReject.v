(** A successful run on the negative file would give a member of the empty
    semantic interpretation. The positive lemma in ProbeMeaning establishes
    semantic membership only. It does not prove that execution accepts. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Access Syntax Denotes Semantics
  Frontend ExportLocated ExportFastDriver BlockInstall HoleAcc NatWfChecks
  SourceCompleteFastBodies SourcePreludeParse SourceFastFrontend ProbeBytes ProbeMeaning ProbeParse.
Import ListNotations ProbeBytes ProbeMeaning.
Unset Implicit Arguments.
Module ProbeReject.
Local Opaque wire ProbeParse.expected ExportLocated.addressSpace
  ExportFastDriver.parseChunks SourceFastFrontend.prepared
  SourcePreludeParse.declarations SourcePreludeParse.state.
Theorem checked_route z chunks mode pins : concatBytes chunks = wire z ->
  SourceFastFrontend.run mode pins chunks =
  SourceFastFrontend.checkResult
    (SourceFastFrontend.prepared mode pins SourcePreludeParse.declarations [record z]).
Proof.
  intro same. unfold SourceFastFrontend.run.
  rewrite SourceFastFrontend.builtin_parsed.
  unfold SourceFastFrontend.preludeResult.
  rewrite (ProbeParse.fast z chunks same).
  cbn [SourceFastFrontend.parseResult].
  rewrite ProbeParse.exact_records. reflexivity.
Qed.
Theorem display_name_invariant mode pins good unresolved :
  concatBytes good = wire Good -> concatBytes unresolved = wire Unresolved ->
  SourceFastFrontend.run mode pins good = SourceFastFrontend.run mode pins unresolved.
Proof.
  intros positive diagnostic.
  rewrite (checked_route Good good mode pins positive).
  rewrite (checked_route Unresolved unresolved mode pins diagnostic).
  reflexivity.
Qed.
Local Opaque SourceFastFrontend.run.
Section Rejection.
Context {V : Type} (C : P.Ops V) (M : P.Meta V) (H : P.Laws C).
Let ST : SetTheory V := fromCore C M H.
Local Existing Instance ST.
Context (OccChoice : P.Meta (V -> @HoleAccessibility.Occ V))
  (TupleExt : forall f g : nat -> V, (forall n, f n = g n) -> f = g)
  (TreeMeta : P.Meta (Accessibility.BT V)).
Theorem rejected (pins : list NatWfChecks.NatWfChecks.PinSet) chunks :
  concatBytes chunks = wire Bad ->
  exists error, SourceFastFrontend.run ModeVerified pins chunks = inl error.
Proof.
  intro same.
  destruct (SourceFastFrontend.run ModeVerified pins chunks) as [error|out] eqn:run;
    [exists error; reflexivity|].
  destruct (SourceCompleteFastBodies.accepted C M H ModeVerified pins eq_refl
    OccChoice TupleExt TreeMeta chunks out run)
    as [_ [st [fuel [last [parsed [_ [_ [_ [bodies _]]]]]]]]].
  rewrite (ProbeParse.fast Bad chunks same) in parsed.
  assert (equality : ProbeParse.expected Bad = st).
  { exact (match parsed in _ = r return match r with inl _ => True | inr z => ProbeParse.expected Bad = z end
           with eq_refl => eq_refl end). }
  subst st.
  rewrite ProbeParse.exact_records in bodies.
  destruct (bodies (header Bad) body (or_introl (or_introl eq_refl))
    (fun _ => 0) (fun _ => empty) [] eq_refl)
    as [v [ty [_ [_ [ht [_ member]]]]]].
  exfalso. exact (@bad_empty V ST (em_cval last) out (fun _ => 0)
    (fun _ => empty) ty ht v member).
Qed.
Theorem check_failure (pins : list NatWfChecks.NatWfChecks.PinSet) chunks :
  concatBytes chunks = wire Bad ->
  exists reason, SourceFastFrontend.run ModeVerified pins chunks =
    inl (SourceFastFrontend.CheckFailure reason).
Proof.
  intro same.
  destruct (rejected pins chunks same) as [error failed].
  rewrite (checked_route Bad chunks ModeVerified pins same) in failed |- *.
  unfold SourceFastFrontend.checkResult in failed |- *.
  destruct (SourceFastFrontend.prepared ModeVerified pins SourcePreludeParse.declarations [record Bad])
    as [reason|out] eqn:prepared; [exists reason; reflexivity|].
  try rewrite prepared in failed. discriminate failed.
Qed.
End Rejection.
End ProbeReject.
Print Assumptions ProbeReject.checked_route.
Print Assumptions ProbeReject.display_name_invariant.
Print Assumptions ProbeReject.rejected.
Print Assumptions ProbeReject.check_failure.
