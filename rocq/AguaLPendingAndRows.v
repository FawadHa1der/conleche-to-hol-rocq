(** A successful install_decl_step and a negative source And guard
    force a protected two-parameter inductive block and a positive
    comparison of the actual converted records. The two canonical
    lists in the source must nevertheless differ. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import Syntax SourceCanon SourcePins X64Words AguaL AguaLAbiLayout
  AguaLArenaHandleBitOps AguaLArenaMemory AguaLArenaNameGraph AguaLArenaNamePhysical
  AguaLArenaNameStores AguaLArenaNameLevelState AguaLFrontUtf8Syntax
  AguaLFrontUtf8Declarations AguaLFrontDeclRichAssembly AguaLPreparedSourceRows
  AguaLInstallSourceSelection AguaLInstallRowName AguaLInstallationCount
  AguaLInstallFoldOrdered AguaCheckerSourceProgram AguaCheckerInstallDeclGuard
  AguaLPendingPinFrame AguaLPendingInstallFrame AguaLPendingCheckDecl
  AguaLRomNamesPins AguaCheckerReservedNameValues AguaLFrontInductiveRowMeaning
  AguaLPendingAndVector AguaLPendingAndCompare
  AguaLPendingPhysicalBounds AguaLPendingRowPersistent AguaLPendingReady AguaLPendingAndNames.
Import ListNotations X64Words AguaL AguaLArenaHandleBitOps AguaLArenaMemory
  AguaLArenaNameGraph AguaLArenaNamePhysical AguaLArenaNameStores AguaLArenaNameLevelState
  AguaLFrontUtf8Syntax AguaLFrontUtf8Declarations AguaLFrontDeclRichAssembly
  AguaLPreparedSourceRows AguaLInstallSourceSelection AguaLInstallFoldOrdered
  AguaLPendingPinFrame AguaLPendingInstallFrame AguaLAbiLayout AguaLFrontInductiveRowMeaning.
Open Scope string_scope.
Open Scope nat_scope.
Unset Implicit Arguments.
Module AguaLPendingAndRows.

Local Opaque AguaCheckerSourceProgram exec invoke U W preparedDecls decodeExpr decodeConstant Name_mem abiFuelM SourcePins.andPinNames SourcePins.andPin SourceCanon.listEqFast.

Lemma form cv value height fields original d :
  DeclarationForm cv value height fields original ->
  decodeDeclaration original = Some d ->
  declarationTag d <> W 6 /\
  SourcePins.andPinOk d = negb (Name_mem (cv_name cv) SourcePins.andPinNames).
Proof.
  intros Form Decode. split.
  - rewrite <- (AguaLPendingCheckDecl.decoded_tag _ _ Decode).
    destruct Form; cbn [declarationTag]; intro Equal; apply (f_equal U) in Equal;
      rewrite !U_W in Equal; discriminate Equal.
  - destruct Form; cbn [decodeDeclaration] in Decode;
      destruct (decodeConstant cv) as [c|] eqn:D; try discriminate.
    all: cbn [optionBind] in Decode.
    all: try (destruct (decodeExpr value); [|discriminate]).
    all: injection Decode as Eq; subst d; cbn [SourcePins.andPinOk];
      rewrite (proj1 (decode_constant_metadata _ _ D)); reflexivity.
Qed.

Local Notation P := AguaCheckerSourceProgram.

Definition Difference levels base i d fuel s :=
  exists infos lower k guardStart checked middle,
    d = DeclInd infos 2 /\
    PermanentIndRow levels base (W (Z.of_nat i)) lower infos 2 /\
    AguaLPendingAndVector.named infos = true /\
    map SourceCanon.canonInfo infos <> map SourceCanon.canonInfo SourcePins.andPin /\
    fuel = Datatypes.S (Datatypes.S k) /\ heap guardStart = heap s /\
    invoke P (exec P (Datatypes.S k)) "and_pin_ok" [W (Z.of_nat i)]
      guardStart = Ok (checked,middle) /\ hd (W 0) checked <> W 0 /\
    AguaLPendingAndCompare.Positive k (W (Z.of_nat i)) (heap guardStart) (heap middle).

Lemma action names levels base raw i d v fuel s values t :
  NameStores names base -> nameScratchOpen names = false -> AguaLPendingAndNames.Pins base ->
  Row levels base raw i d -> Live base (heap s) ->
  invoke P (exec P fuel) "install_decl_step" [W (Z.of_nat i);v] s = Ok (values,t) ->
  SourcePins.andPinOk d = false -> Difference levels base i d fuel s.
Proof.
  intros Stores Closed PinsAt (original & At & Decode & Full) Kept Call Reject.
  destruct (checker_install_decl_guard _ _ _ _ _ _ Call)
    as (j & guardStart & checked & middle & actionStart & returned & done &
      Depth & Start & Guard & Pass & _).
  rewrite <- Start in Kept.
  destruct Full as [[Ordinary _]|(infos & params & lower & Block & Permanent & _)].
  - exfalso. destruct (AguaLInstallRowName.ordinary names levels base base
      (W (Z.of_nat i)) original Stores eq_refl Ordinary)
      as (cv & value & _ & Name & Form).
    destruct (form _ _ _ _ _ _ Form Decode) as [Other Pin].
    rewrite <- (AguaLPendingCheckDecl.decoded_tag _ _ Decode),
      <- (physical_tag levels base base (W (Z.of_nat i)) original eq_refl Ordinary) in Other.
    rewrite Pin, (AguaLPendingAndNames.ordinary names base (W (Z.of_nat i)) (cv_name cv)
      j guardStart checked middle Stores Closed PinsAt
      (proj1 Kept) Other Name Guard Pass) in Reject. discriminate.
  - rewrite Decode in Block. injection Block as Same. subst d.
    change (negb (AguaLPendingAndVector.named infos) ||
      (Nat.eqb params 2 && SourceCanon.listEqFast infos SourcePins.andPin) = false) in Reject.
    apply orb_false_iff in Reject as [Hit Bad]. apply negb_false_iff in Hit.
    destruct (AguaLPendingAndCompare.guard_yes names levels base lower infos params j
      (W (Z.of_nat i)) guardStart checked middle Stores Closed PinsAt Kept Permanent Hit Guard Pass)
      as [Two (k & K & Yes)].
    subst params. subst j.
    exists infos,lower,k,guardStart,checked,middle.
    split; [reflexivity|]. split; [exact Permanent|]. split; [exact Hit|]. split.
    + intro SameLists. apply (proj2 (SourceCanon.listEqFast_spec infos SourcePins.andPin)) in SameLists.
      rewrite SameLists in Bad. discriminate.
    + exact (conj Depth (conj Start (conj Guard (conj Pass Yes)))).
Qed.

Lemma select lo hi a m result final :
  Ordered P "install_decl_step" lo hi a m result final ->
  forall i, lo <= i < hi ->
    exists v fuel start values middle,
      Ordered P "install_decl_step" lo i a m v (heap start) /\
      invoke P (exec P fuel) "install_decl_step" [W (Z.of_nat i);v] start = Ok (values,middle) /\
      Ordered P "install_decl_step" (Datatypes.S i) hi (hd (W 0) values) (heap middle) result final.
Proof.
  intro Run. induction Run as [j a m|
    j limit a m fuel start returned middle result last Less Begin Call Tail IH];
    intros i Inside; [lia|].
  destruct (Nat.eq_dec j i) as [Same|Other].
  - subst i. exists a,fuel,start,returned,middle.
    split; [rewrite Begin; constructor|exact (conj Call Tail)].
  - destruct (IH i ltac:(lia)) as (v & k & s & values & t & Prefix & Step & Suffix).
    exists v,k,s,values,t. split; [|exact (conj Step Suffix)].
    exact (AguaLInstallFoldOrdered.next P "install_decl_step" j i a m fuel start
      returned middle v (heap s) ltac:(lia) Begin Call Prefix).
Qed.

Lemma live_prefix base lo hi a m result final :
  Ordered P "install_decl_step" lo hi a m result final ->
  Live base m -> Live base final.
Proof.
  intro Run. induction Run as [j a m|
    j limit a m fuel start returned middle result last Less Begin Call Tail IH]; intro Before.
  - exact Before.
  - rewrite <- Begin in Before.
    exact (IH (AguaLPendingInstallFrame.keep "install_decl_step" _ _ _ _ _ base
      eq_refl eq_refl Call Before)).
Qed.

Definition AtIndex user levels base i d :=
  exists k first pv pinned v fuel start values middle result final,
    abiFuelM = Datatypes.S k /\ heap first = base /\
    invoke P (exec P k) "intern_all_pins" [] first = Ok (pv,pinned) /\
    Ordered P "install_decl_step" 0 i (W 0) (heap pinned) v (heap start) /\
    Live base (heap start) /\
    invoke P (exec P fuel) "install_decl_step" [W (Z.of_nat i);v] start = Ok (values,middle) /\
    Ordered P "install_decl_step" (Datatypes.S i) (List.length (preparedDecls user))
      (hd (W 0) values) (heap middle) result final /\
    Difference levels base i d fuel start.

Theorem prepared input user levels base m count i d :
  AguaLPendingReady.Prepared input user levels base m count ->
  nth_error (preparedDecls user) i = Some d -> SourcePins.andPinOk d = false ->
  AtIndex user levels base i d.
Proof.
  intros (names & lists & graph & raw & k & signal & first & last &
    _ & State & _ & _ & RowsAt & Closed & Pins & Zero & Fuel & _ & Heap & EndHeap & Run) Here Bad.
  subst base.
  destruct (AguaLInstallationCount.traversal k first signal last
    (List.length (preparedDecls user)) (proj1 RowsAt) Run)
    as (pv & pinned & acc & folded & packed & compacted & Intern & _ & _ & Order & _ & Pack & Last).
  pose proof (state_names _ _ _ State) as Stores.
  assert (Flag : nameScratchOpen names = false).
  { rewrite <- (proj1 (proj1 Stores)).
    unfold AguaLPendingRowPersistent.Closed, AguaLPendingPhysicalBounds.Closed in Closed.
    rewrite Closed, X64Words.eqb_refl. reflexivity. }
  assert (Inside : i < List.length (preparedDecls user)).
  { apply nth_error_Some. rewrite Here. discriminate. }
  destruct (select _ _ _ _ _ _ Order i ltac:(lia))
    as (v & fuel & start & values & middle & Prefix & Call & Suffix).
  pose proof (AguaLPendingInstallFrame.keep "intern_all_pins" _ _ _ _ _ (heap first)
    eq_refl eq_refl Intern (conj (conj eq_refl eq_refl) (conj eq_refl eq_refl))) as FrameAt.
  pose proof (live_prefix _ _ _ _ _ _ _ Prefix FrameAt) as Kept.
  exists k,first,pv,pinned,v,fuel,start,values,middle,acc,(heap folded).
  split; [exact Fuel|]. split; [reflexivity|]. split; [exact Intern|]. split; [exact Prefix|].
  split; [exact Kept|]. split; [exact Call|]. split; [exact Suffix|].
  exact (action names levels (heap first) raw i d v fuel start values middle Stores Flag
    (AguaLPendingAndNames.pinned _ Pins) (proj1 (proj1 (proj2 RowsAt) i d) Here)
    Kept Call Bad).
Qed.
End AguaLPendingAndRows.
