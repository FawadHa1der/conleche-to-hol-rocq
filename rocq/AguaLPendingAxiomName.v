(** Compare the precise row name to each pin used by the axiom checker.
    The raw row name is preserved by declaration decoding. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool ZArith.ZArith.
From ConLeche Require Import Syntax SourceHoistDecodedMetadata X64Words AguaL
  AguaLArenaMemory AguaLArenaNameGraph AguaLArenaNameStores AguaLFrontNameMeaning
  AguaLFrontPersistentNameEquality AguaLPreparedSourceRows AguaLInstallRowName
  AguaLInstallSourceSelection AguaLRomNamePins AguaLRomNamesPins AguaLRomNamesAt
  AguaLPinAt AguaLArenaPromotionList AguaLEnvPromoteCv AguaLPendingPinFrame
  AguaLPendingChoice AguaCheckerSourceProgram AguaCheckerSourcePart040
  AguaCheckerReservedNameValues.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaNameGraph
  AguaLArenaNameStores AguaLFrontNameMeaning AguaLPreparedSourceRows
  AguaLInstallRowName AguaLInstallSourceSelection AguaLRomNamePins
  AguaLRomNamesPins AguaLPendingPinFrame AguaLPendingChoice.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingAxiomName.

Lemma code : lookup AguaCheckerSourceProgram "pin_at" = Some AguaLPinAt.exactPinAt.
Proof. reflexivity. Qed.

Lemma quot_pin : nth_error checkerReservedPrimaryNames 4 = Some quotSoundName.
Proof. reflexivity. Qed.
Lemma sorry_pin : nth_error checkerReservedPrimaryNames 13 = Some sorryAxName.
Proof. reflexivity. Qed.
Lemma other_pins :
  forall j : nat, In j [32%nat;33%nat;42%nat;45%nat;46%nat] ->
    exists name, nth_error checkerReservedPrimaryNames j = Some name /\
      Name_eqb sorryAxName name = false.
Proof.
  intros j [<-|[<-|[<-|[<-|[<-|[]]]]]]; eexists; split; reflexivity.
Qed.

Local Opaque AguaCheckerSourceProgram exec invoke run W U add Name_eqb X64Words.eqb.

Theorem no_basis base i kind : ContextAt base i (DeclBasis kind) -> False.
Proof.
  intros (graph & levels & raw & (original & At & Decode & Full) & Stores & _).
  destruct Full as [[Ordinary _]|(infos & params & lower & Block & _)].
  - destruct (AguaLInstallRowName.ordinary graph levels base base (W (Z.of_nat i))
      original Stores eq_refl Ordinary) as (cv & body & Names & _).
    rewrite <- (SourceHoistDecodedMetadata.names _ _ Decode) in Names. discriminate.
  - rewrite Decode in Block. discriminate.
Qed.

Lemma row_name base i cv :
  ContextAt base i (DeclAxiom cv) ->
  FrontNameMeaning base (installName base (W (Z.of_nat i))) (cv_name cv).
Proof.
  intros (graph & levels & raw & (original & At & Decode & Full) & Stores & _).
  destruct Full as [[Ordinary _]|(infos & params & lower & Block & _)].
  - exact (physical_name graph levels base base (W (Z.of_nat i)) original (cv_name cv)
      Stores eq_refl Ordinary (eq_sym (SourceHoistDecodedMetadata.names _ _ Decode))).
  - rewrite Decode in Block. discriminate.
Qed.

Definition cell base j := readWord base (tier0 128) (add (W 1) (W (Z.of_nat j))).
Definition key base i := installName base (W (Z.of_nat i)).

Lemma compare base i cv j name :
  ContextAt base i (DeclAxiom cv) ->
  nth_error checkerReservedPrimaryNames j = Some name ->
  X64Words.eqb (key base i) (cell base j) = Name_eqb (cv_name cv) name.
Proof.
  intros Source Pin. pose proof (row_name _ _ _ Source) as Key.
  destruct Source as (graph & levels & raw & _ & Stores & Closed & Pins).
  exact (AguaLFrontPersistentNameEquality.comparison graph base _ _ _ _
    Stores Closed Key (AguaLRomNamesAt.at_position _ _ _ j name Pins Pin)).
Qed.

Lemma different base i cv j :
  ContextAt base i (DeclAxiom cv) -> Name_eqb (cv_name cv) sorryAxName = true ->
  In j [32%nat;33%nat;42%nat;45%nat;46%nat] ->
  X64Words.eqb (key base i) (cell base j) = false.
Proof.
  intros Source Sorry Member. destruct (other_pins j Member) as (name & Pin & Diff).
  rewrite (compare _ _ _ _ _ Source Pin). apply Syntax.Name_eqb_eq in Sorry.
  rewrite Sorry. exact Diff.
Qed.

Lemma pin_read base k m j values after :
  Frame base m ->
  run AguaCheckerSourceProgram k "pin_at" [W (Z.of_nat j)] m = Ok (values,after) ->
  values = [cell base j] /\ after = m.
Proof.
  intros [_ Pins] Run.
  destruct (AguaLPinAt.execution _ _ _ _ _ _ _ code
    (AguaLEnvPromoteCv.from_run _ _ _ _ _ _ Run)) as (Values & StateEq & _).
  split.
  - rewrite Values. unfold cell, readWord. cbn [heap]. rewrite Pins. reflexivity.
  - exact (f_equal heap StateEq).
Qed.

End AguaLPendingAxiomName.
Print Assumptions AguaLPendingAxiomName.no_basis AguaLPendingAxiomName.compare
  AguaLPendingAxiomName.different AguaLPendingAxiomName.pin_read.
