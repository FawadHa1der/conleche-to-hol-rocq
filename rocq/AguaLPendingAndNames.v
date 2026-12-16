(** On a successful ordinary installation the masked name is unequal to
    the three protected And names.  The comparisons run on the live heap,
    while name meaning and canonicality are needed only at preparation. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool ZArith.ZArith.
From ConLeche Require Import Syntax SourcePins X64Words X64CompilerBin AguaL AguaLStage
  AguaLArenaMemory AguaLArenaNameGraph AguaLArenaNameStores AguaLFrontNameMeaning
  AguaLFrontIdGet AguaLFrontPersistentNameEquality AguaLRomNamePins AguaLRomNamesPins
  AguaLRomNamesAt AguaCheckerReservedNameValues AguaCheckerSourceProgram
  AguaLErecCiWrites AguaLInstallRowName AguaLPendingPinGuard AguaLPendingPinFrame.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLArenaMemory
  AguaLArenaNameGraph AguaLArenaNameStores AguaLFrontNameMeaning AguaLFrontIdGet
  AguaLRomNamePins AguaLRomNamesPins AguaLRomNamesAt AguaLErecCiWrites
  AguaLInstallRowName AguaLPendingPinFrame.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingAndNames.
Local Notation P := AguaCheckerSourceProgram.

Lemma literal :
  nth_error checkerReservedPrimaryNames 11 = Some SourcePins.andName /\
  nth_error checkerReservedPrimaryNames 48 = Some SourcePins.andIntroName /\
  nth_error checkerReservedPrimaryNames 49 = Some SourcePins.andRecName.
Proof. split; [reflexivity|]. split; reflexivity. Qed.

Definition Pins base :=
  NamePinAt base (W 12) SourcePins.andName /\
  NamePinAt base (W 49) SourcePins.andIntroName /\
  NamePinAt base (W 50) SourcePins.andRecName.

Lemma pinned base : NamesPinned base (W 1) checkerReservedPrimaryNames -> Pins base.
Proof.
  intro Ready. destruct literal as [A [B C]]. split.
  - exact (at_position _ _ _ _ _ Ready A).
  - split; [exact (at_position _ _ _ _ _ Ready B)|exact (at_position _ _ _ _ _ Ready C)].
Qed.

Local Opaque W U add mul X64Words.eqb ld64 AguaCheckerSourceProgram checkerReservedPrimaryNames.

Definition hit j n := Compare AguaL.Eq (Var j) (Ld64 128 (Const (W n))).
Definition test j := COr (hit j 12) (COr (hit j 49) (hit j 50)).

Lemma hit_value graph base s j name n pin :
  NameStores graph base -> nameScratchOpen graph = false ->
  words (heap s) (tier0 128) = words base (tier0 128) ->
  FrontNameMeaning base (locals s j) name -> NamePinAt base (W n) pin ->
  forall b, evalC (hit j n) s = Ok b -> b = Syntax.Name_eqb name pin.
Proof.
  intros Stores Closed Frame128 Key Pin b Run.
  cbn [hit evalC evalE evalCmp bind] in Run.
  destruct (ld64 (heap s) (tier0 128) (W n)) as [raw|err] eqn:Read;
    cbn [bind evalCmp] in Run; [|discriminate].
  injection Run as Equal. subst b.
  pose proof (front_id_ld64 _ _ _ _ Read) as Cell.
  unfold readWord in Cell. rewrite Frame128 in Cell. subst raw.
  exact (AguaLFrontPersistentNameEquality.comparison graph base _ _ name pin Stores Closed Key Pin).
Qed.

Lemma disjunction a b s x y :
  (forall v, evalC a s = Ok v -> v = x) ->
  (forall v, evalC b s = Ok v -> v = y) ->
  forall v, evalC (COr a b) s = Ok v -> v = x || y.
Proof.
  intros A B v Run. cbn [evalC] in Run.
  revert A Run. destruct (evalC a s) as [[|]|err]; intros A Run;
    cbn [bind] in Run; [| |discriminate].
  - rewrite <- (A true eq_refl). injection Run as Equal. subst v. reflexivity.
  - rewrite <- (A false eq_refl). exact (B _ Run).
Qed.

Lemma tested graph base s j name :
  NameStores graph base -> nameScratchOpen graph = false ->
  words (heap s) (tier0 128) = words base (tier0 128) ->
  FrontNameMeaning base (locals s j) name -> Pins base ->
  forall b, evalC (test j) s = Ok b -> b = Syntax.Name_mem name SourcePins.andPinNames.
Proof.
  intros Stores Closed Same Key [A [B C]].
  cbn [SourcePins.andPinNames Syntax.Name_mem]. rewrite orb_false_r.
  exact (disjunction _ _ s _ _
    (hit_value graph base s j name 12 _ Stores Closed Same Key A)
    (disjunction _ _ s _ _
      (hit_value graph base s j name 49 _ Stores Closed Same Key B)
      (hit_value graph base s j name 50 _ Stores Closed Same Key C))).
Qed.

Definition checks c := Seq (Ite c (Return [Const (W 0)]) Skip) (Return [Const (W 1)]).

Lemma passed k c s sig t :
  step P (exec P k) (checks c) s = Ok (sig,t) ->
  hd (W 0) (retVal sig) <> W 0 -> evalC c s = Ok false.
Proof.
  intros Run Pass. cbn [checks step] in Run.
  destruct (evalC c s) as [[|]|err]; cbn [bind step evalArgs evalE] in Run;
    [|reflexivity|discriminate].
  injection Run as Signal Final. subst sig. exfalso. apply Pass. reflexivity.
Qed.

Lemma simple_code : AguaLPendingPinGuard.simple =
  Seq (Assign 1 (Binary BAnd (AguaLPendingPinGuard.field 2) (Const (W 4294967295))))
    (checks (test 1)).
Proof. reflexivity. Qed.

Local Opaque checks.
Lemma simple graph base s name k sig t :
  NameStores graph base -> nameScratchOpen graph = false -> Pins base ->
  Frame base (heap s) ->
  FrontNameMeaning base (installName base (locals s 0)) name ->
  step P (exec P k) AguaLPendingPinGuard.simple s = Ok (sig,t) ->
  hd (W 0) (retVal sig) <> W 0 ->
  Syntax.Name_mem name SourcePins.andPinNames = false.
Proof.
  intros Stores Closed PinsAt Kept Key Run Pass.
  rewrite simple_code in Run.
  cbn [AguaLPendingPinGuard.field step evalE evalBin bind] in Run.
  destruct (ld64 (heap s) (tier0 67) (add (W 2) (mul (W 8) (locals s 0))))
    as [raw|err] eqn:Read; cbn [bind] in Run; [|discriminate].
  pose proof (AguaLPendingPinFrame.field _ _ _ _ Kept Read) as NameAt. subst raw.
  set (site := setLoc s 1 (installName base (locals s 0))).
  pose proof (passed k (test 1) site sig t Run Pass) as Hit.
  symmetry. exact (tested graph base site 1 name Stores Closed (proj2 Kept) Key PinsAt false Hit).
Qed.

Local Opaque AguaLPendingPinGuard.block AguaLPendingPinGuard.simple.
Theorem ordinary graph base i name fuel s values t :
  NameStores graph base -> nameScratchOpen graph = false -> Pins base ->
  Frame base (heap s) -> declWord base i 1 <> W 6 ->
  FrontNameMeaning base (installName base i) name ->
  invoke P (exec P fuel) "and_pin_ok" [i] s = Ok (values,t) ->
  hd (W 0) values <> W 0 ->
  Syntax.Name_mem name SourcePins.andPinNames = false.
Proof.
  intros Stores Closed PinsAt Kept Other Key Call Pass.
  destruct (@invoke_body _ _ _ _ _ _ _ _ AguaLPendingPinGuard.lookup_guard Call)
    as (sig & last & Run & Values & Final).
  rewrite Values in Pass.
  destruct fuel as [|k]; [discriminate|]. rewrite exec_unroll in Run.
  cbn [body AguaLPendingPinGuard.guardBody AguaLPendingPinGuard.field
    step evalC evalE evalCmp bind heap] in Run.
  destruct (ld64 (heap s) (tier0 128) (W 0)) as [pin|err];
    cbn [bind] in Run; [|discriminate].
  destruct (X64Words.eqb pin (W 0));
    cbn [step evalE evalBin bind heap locals localsInit nth] in Run; [discriminate|].
  destruct (ld64 (heap s) (tier0 67) (add (W 1) (mul (W 8) i)))
    as [tag|err] eqn:Tag; cbn [step evalC evalE evalCmp bind locals setLoc Nat.eqb] in Run;
    [|discriminate].
  set (site := setLoc (State (heap s) (localsInit [i])) 2 tag) in *.
  destruct (X64Words.eqb tag (W 6)) eqn:Six; cbn [bind step] in Run.
  - exfalso. apply Other. apply X64Words.eqb_spec in Six.
    exact (eq_trans (eq_sym (AguaLPendingPinFrame.field _ _ _ _ Kept Tag)) Six).
  - exact (simple graph base site name k sig last Stores Closed PinsAt Kept Key Run Pass).
Qed.
End AguaLPendingAndNames.
