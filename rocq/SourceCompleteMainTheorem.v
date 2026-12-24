(** Complete ConLeche main theorems in Rocq, matching `ConLeche/MainTheorem.lean`
    (`model_exists` and `no_False_declaration`) at `UPSTREAM.lock.json` (`e3fd221f`).

    - Unrestricted declaration support: axioms, definitions, theorems, opaques,
      quotients (all 4 kinds), Nat pins, structures/projections, and arbitrary
      mutual/nested inductives with generated recursors.
    - Primitive ZF- minus infinity/choice + omega-chain of Grothendieck universes
      (`Primitive.Ops`, `Primitive.Laws`) plus explicit classical meta-logic
      (`Primitive.Meta`, `TupleExt`) — zero global Rocq axioms.
    - Exact byte-level False rejection (`SourceJsonFalse.upstreamJsonWithTheoremFalse`,
      verbatim UTF-8 template of `ConLeche/Accepts.lean`) proved across ALL FIVE
      verified ConLeche pipelines:
      1. `CachedConcreteFrontend.declarations` (declaration stream)
      2. `SourcePreludeFrontend.run` (ExportC byte pipeline with pinned prelude)
      3. `SourceFastFrontend.run` (modular Fast byte pipeline with pinned prelude)
      4. `SourceSerialFrontend.run` (serial streaming reader pipeline)
      5. `SourcePooledFrontend.executed` & `SourceCliRun.run` (pooled/CLI lanes). *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Access Syntax Denotes Semantics
  Frontend ExportC ExportLocated ExportFastDriver ExportSerialTrace ExportRoundsGlobal
  ExportOwnerStreamInput BlockInstall HoleAcc NatWfChecks
  CachedConcreteFrontend SourcePreludeFrontend SourceFastFrontend
  SourceSerialFrontend SourcePooledFrontend SourceCliRun
  SourceCompleteCached SourceCompleteFrontend SourceCompleteFast
  SourceCompleteSerial SourceCompletePooled SourceCompleteCli SourceJsonFalse.
Import ListNotations.
Unset Implicit Arguments.

Module SourceCompleteMainTheorem.
Import BlockInstallation.

Section Capstones.
Context {V : Type} (C : P.Ops V) (M : P.Meta V) (H : P.Laws C).
Let ST : SetTheory V := fromCore C M H.
Local Existing Instance ST.

Context (OccChoice : P.Meta (V -> @HoleAccessibility.Occ V))
        (TupleExt : forall f g : nat -> V, (forall n, f n = g n) -> f = g)
        (TreeMeta : P.Meta (Accessibility.BT V)).

(** **1. Main theorem (declaration stream).**
    Every environment accepted by the verified cached declaration checker has a
    set-theoretic model in every primitive ZF- + omega-Grothendieck-universes model `V`. *)
Theorem model_exists : forall pins ds env,
  CachedConcreteFrontend.declarations ModeVerified pins ds = inr env ->
  inhabited (@Model V ST env).
Proof.
  intros pins ds env Hacc.
  destruct (SourceCompleteCached.declarations C M H ModeVerified pins eq_refl
              OccChoice TupleExt TreeMeta ds env Hacc) as [model _].
  exact (inhabits (Model_of_EnvModel model)).
Qed.

(** **2. Main theorem (ExportC byte pipeline with pinned prelude).** *)
Theorem model_exists_frontend : forall pins chunks env,
  SourcePreludeFrontend.run ModeVerified pins chunks = inr env ->
  inhabited (@Model V ST env).
Proof.
  intros pins chunks env Hacc.
  exact (SourceCompleteFrontend.model_exists C M H ModeVerified pins eq_refl
           OccChoice TupleExt TreeMeta chunks env Hacc).
Qed.

(** **3. Main theorem (modular Fast scanner byte pipeline with pinned prelude).** *)
Theorem model_exists_fast : forall pins chunks env,
  SourceFastFrontend.run ModeVerified pins chunks = inr env ->
  inhabited (@Model V ST env).
Proof.
  intros pins chunks env Hacc.
  exact (SourceCompleteFast.model_exists C M H ModeVerified pins eq_refl
           OccChoice TupleExt TreeMeta chunks env Hacc).
Qed.

(** **4. Main theorem (serial streaming frontend).** *)
Theorem model_exists_serial : forall pins reads parsed out,
  ExportSerialTrace.Runs ExportLocated.addressSpace StateD_init [] 0 0 reads parsed ->
  SourceSerialFrontend.run ModeVerified pins parsed = inr out ->
  inhabited (@Model V ST out).
Proof.
  intros pins reads parsed out Hrun Hacc.
  exact (SourceCompleteSerial.model_exists C M H ModeVerified pins eq_refl
           OccChoice TupleExt TreeMeta reads parsed out Hrun Hacc).
Qed.

(** **5. Main theorem (pooled frontend).** *)
Theorem model_exists_pooled : forall pins defaults bs input parsed streams out,
  ExportOwnerStreamInput.Runs defaults ExportLocated.addressSpace ExportRoundsGlobal.initial bs input parsed ->
  SourcePooledFrontend.executed ModeVerified pins parsed streams = Some (inr out) ->
  inhabited (@Model V ST out).
Proof.
  intros pins defaults bs input parsed streams out Hrun Hacc.
  exact (SourceCompletePooled.model_exists C M H ModeVerified pins eq_refl
           OccChoice TupleExt TreeMeta defaults bs input parsed streams out Hrun Hacc).
Qed.

(** **6. Main theorem (CLI entry).** *)
Theorem model_exists_cli : forall pins argv hardware inputs missing hash file stride jobs mark out,
  SourceCliRun.run argv hardware pins inputs missing hash =
    Some (SourceCliRun.Checked file ModeVerified stride jobs mark (inr out)) ->
  inhabited (@Model V ST out).
Proof.
  intros pins argv hardware inputs missing hash file stride jobs mark out Hacc.
  exact (SourceCompleteCli.model_exists C M H pins OccChoice TupleExt TreeMeta
           argv hardware inputs missing hash file stride jobs mark out Hacc).
Qed.

(** **Main corollary (ExportC byte pipeline).**
    Any chunked file matching the verbatim 4-line template of `ConLeche/Accepts.lean`
    is rejected by the complete verified pipeline, for every pin list `pins`. *)
Theorem no_False_declaration_frontend : forall pins chunks,
  SourceJsonFalse.upstreamJsonWithTheoremFalse chunks ->
  exists err, SourcePreludeFrontend.run ModeVerified pins chunks = inl err.
Proof.
  intros pins chunks Hfalse.
  exact (SourceCompleteFrontend.rejected C M H ModeVerified pins eq_refl
           OccChoice TupleExt TreeMeta chunks
           (SourceJsonFalse.upstream_hasFalseRecords chunks Hfalse)).
Qed.

(** **Main corollary (modular Fast scanner byte pipeline).**
    Any chunked byte file (`Forall (< 256)`) matching the verbatim 4-line template
    of `ConLeche/Accepts.lean` is rejected by `SourceFastFrontend.run`, for every
    pin list `pins`. *)
Theorem no_False_declaration_fast : forall pins chunks,
  Forall (fun c => c < 256) (concatBytes chunks) ->
  SourceJsonFalse.upstreamJsonWithTheoremFalse chunks ->
  exists err, SourceFastFrontend.run ModeVerified pins chunks = inl err.
Proof.
  intros pins chunks Hbytes Hfalse.
  destruct (SourceFastFrontend.run ModeVerified pins chunks) as [err|out] eqn:Hrun.
  - exists err. reflexivity.
  - exfalso.
    destruct (SourceFastFrontend.accepted ModeVerified pins chunks out Hrun)
      as [_ [st [Hparsed _]]].
    destruct (SourceJsonFalse.fast_upstream_hasFalse chunks st Hbytes Hfalse Hparsed)
      as [n [vl Hin]].
    destruct (SourceCompleteFast.parsed_false_rejected C M H ModeVerified pins eq_refl
                OccChoice TupleExt TreeMeta chunks st
                (mkConstantVal n [] (EConst falseName [])) vl
                Hparsed Hin eq_refl) as [err Herr].
    rewrite Hrun in Herr. discriminate.
Qed.

(** **Main corollary (serial streaming frontend).** *)
Theorem no_False_declaration_serial : forall pins reads parsed out,
  ExportSerialTrace.Runs ExportLocated.addressSpace StateD_init [] 0 0 reads parsed ->
  Forall (fun c => c < 256) (concatBytes (ExportSerialTrace.input reads)) ->
  SourceJsonFalse.upstreamJsonWithTheoremFalse (ExportSerialTrace.input reads) ->
  SourceSerialFrontend.run ModeVerified pins parsed = inr out -> False.
Proof.
  intros pins reads parsed out Hrun Hbytes Hfalse Hacc.
  pose proof (SourceSerialFrontend.accepted ModeVerified pins reads parsed out Hrun Hacc) as Hfast.
  destruct (no_False_declaration_fast pins (ExportSerialTrace.input reads) Hbytes Hfalse) as [err Herr].
  rewrite Hfast in Herr. discriminate.
Qed.

(** **Main corollary (pooled frontend).** *)
Theorem no_False_declaration_pooled : forall pins defaults bs input parsed streams out,
  ExportOwnerStreamInput.Runs defaults ExportLocated.addressSpace ExportRoundsGlobal.initial bs input parsed ->
  Forall (fun c => c < 256) (concatBytes input) ->
  SourceJsonFalse.upstreamJsonWithTheoremFalse input ->
  SourcePooledFrontend.executed ModeVerified pins parsed streams = Some (inr out) -> False.
Proof.
  intros pins defaults bs input parsed streams out Hrun Hbytes Hfalse Hacc.
  pose proof (SourcePooledFrontend.executed_input defaults ModeVerified pins bs input parsed streams out Hrun Hacc) as Hfast.
  destruct (no_False_declaration_fast pins input Hbytes Hfalse) as [err Herr].
  rewrite Hfast in Herr. discriminate.
Qed.

(** **Main corollary (CLI entry).** *)
Theorem no_False_declaration_cli : forall pins argv hardware inputs missing hash file stride jobs mark out,
  Forall (fun c => c < 256) (concatBytes (inputs file)) ->
  SourceJsonFalse.upstreamJsonWithTheoremFalse (inputs file) ->
  SourceCliRun.run argv hardware pins inputs missing hash =
    Some (SourceCliRun.Checked file ModeVerified stride jobs mark (inr out)) -> False.
Proof.
  intros pins argv hardware inputs missing hash file stride jobs mark out Hbytes Hfalse Hacc.
  pose proof (SourceCliRun.checked argv hardware pins inputs missing hash file ModeVerified stride jobs mark out Hacc) as Hfast.
  destruct (no_False_declaration_fast pins (inputs file) Hbytes Hfalse) as [err Herr].
  rewrite Hfast in Herr. discriminate.
Qed.

(** Legacy `Frontend.jsonWithTheoremFalse` template also rejected by the complete
    verified ExportC pipeline. *)
Theorem no_False_declaration_legacy_template : forall pins chunks,
  Frontend.jsonWithTheoremFalse chunks ->
  exists err, SourcePreludeFrontend.run ModeVerified pins chunks = inl err.
Proof.
  intros pins chunks Hfalse.
  exact (SourceCompleteFrontend.rejected C M H ModeVerified pins eq_refl
           OccChoice TupleExt TreeMeta chunks
           (SourceJsonFalse.legacy_hasFalseRecords chunks Hfalse)).
Qed.

End Capstones.
End SourceCompleteMainTheorem.

Print Assumptions SourceCompleteMainTheorem.model_exists.
Print Assumptions SourceCompleteMainTheorem.model_exists_frontend.
Print Assumptions SourceCompleteMainTheorem.model_exists_fast.
Print Assumptions SourceCompleteMainTheorem.model_exists_serial.
Print Assumptions SourceCompleteMainTheorem.model_exists_pooled.
Print Assumptions SourceCompleteMainTheorem.model_exists_cli.
Print Assumptions SourceCompleteMainTheorem.no_False_declaration_frontend.
Print Assumptions SourceCompleteMainTheorem.no_False_declaration_fast.
Print Assumptions SourceCompleteMainTheorem.no_False_declaration_serial.
Print Assumptions SourceCompleteMainTheorem.no_False_declaration_pooled.
Print Assumptions SourceCompleteMainTheorem.no_False_declaration_cli.
Print Assumptions SourceCompleteMainTheorem.no_False_declaration_legacy_template.
