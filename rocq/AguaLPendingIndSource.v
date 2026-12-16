(** The recursor guard compares all grouped constructor names with the raw
    constructor stream. It also checks the numbers of formers and recursors.
    Thus every successfully installed block, even a mutual block with
    auxiliary recursors, contributes exactly its raw number of records. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockParts BlockInstall BlockRecCheck SourcePins
  CachedState CachedYields CachedDeclarationChecks CachedImmediate CachedBlockRecCheck
  CachedBlockTail CachedSkelBlock CachedInstallDriver SourceRecordInstall
  AguaLPendingSourceWidth.
Import ListNotations.
Open Scope nat_scope.
Unset Implicit Arguments.
Module AguaLPendingIndSource.
Import BlockInstallation CachedState CachedYields AguaLPendingSourceWidth.
Module B := InductiveBlocks.
Local Opaque SourcePins.basisPinHit B.blockParts.

Lemma recs block : forall rs,
  B.blockSplitRecs block = Some rs -> List.length rs = List.length block.
Proof.
  induction block as [|ci rest IH]; intros rs Split.
  - injection Split as Eq. subst rs. reflexivity.
  - destruct ci; cbn [B.blockSplitRecs] in Split; try discriminate.
    destruct (B.blockSplitRecs rest) as [tail|] eqn:Later; [|discriminate].
    injection Split as Eq. subst rs. cbn [List.length].
    apply (f_equal S). apply IH. first [reflexivity|exact Later].
Qed.

Lemma tail_size block : forall cs rs,
  B.blockSplitCtors block = Some (cs,rs) ->
  List.length cs + List.length rs = List.length block.
Proof.
  induction block as [|ci rest IH]; intros cs rs Split.
  - injection Split as C R. subst cs rs. reflexivity.
  - destruct ci; cbn [B.blockSplitCtors] in Split; try discriminate.
    + destruct (B.blockSplitCtors rest) as [[ctors other]|] eqn:Later; [|discriminate].
      cbn [option_map fst snd] in Split. injection Split as C R. subst cs rs.
      cbn [List.length Nat.add]. apply (f_equal S). apply IH. first [reflexivity|exact Later].
    + match type of Split with
      | context [B.blockSplitRecs ?xs] =>
          destruct (B.blockSplitRecs xs) as [allRecs|] eqn:Read; [|discriminate]
      end.
      injection Split as C R. subst cs rs. exact (recs _ _ Read).
Qed.

Theorem split_size block : forall ts cs rs,
  B.blockSplit block = Some (ts,(cs,rs)) ->
  List.length ts + List.length cs + List.length rs = List.length block.
Proof.
  induction block as [|ci rest IH]; intros ts cs rs Split.
  - injection Split as T C R. subst ts cs rs. reflexivity.
  - destruct ci; cbn [B.blockSplit] in Split; try discriminate.
    + destruct (B.blockSplit rest) as [[forms [ctors recurs]]|] eqn:Later; [|discriminate].
      cbn [option_map fst snd] in Split. injection Split as T C R. subst ts cs rs.
      cbn [List.length Nat.add]. apply (f_equal S). apply IH. first [reflexivity|exact Later].
    + match type of Split with
      | context [B.blockSplitCtors ?xs] =>
          destruct (B.blockSplitCtors xs) as [[ctors recurs]|] eqn:Read; [|discriminate]
      end.
      injection Split as T C R. subst ts cs rs. exact (tail_size _ _ _ Read).
    + match type of Split with
      | context [B.blockSplitCtors ?xs] =>
          destruct (B.blockSplitCtors xs) as [[ctors recurs]|] eqn:Read; [|discriminate]
      end.
      injection Split as T C R. subst ts cs rs. exact (tail_size _ _ _ Read).
Qed.

Lemma ctor_size p : List.length (B.allCtors p) = B.numCtors p.
Proof.
  unfold B.allCtors, B.numCtors.
  induction (B.bs_members p) as [|ms tail IH]; [reflexivity|].
  cbn [map concat B.numCtorsOf]. rewrite length_app, IH. reflexivity.
Qed.

Theorem guarded sh block :
  GeneratedRecursorCheck.targetRecPins sh block = ret tt ->
  shape_width sh = List.length block.
Proof.
  intro Run. unfold GeneratedRecursorCheck.targetRecPins in Run.
  do 5 (apply bind_ok in Run as [ [] [_ Run] ]).
  destruct (B.blockSplit block) as [[ts [cs rs]]|] eqn:Split; [|discriminate].
  apply guard_ok in Run as [Guard _].
  apply andb_true_iff in Guard as [Lengths Names].
  apply andb_true_iff in Lengths as [Former Rec].
  apply Nat.eqb_eq in Former. apply Nat.eqb_eq in Rec.
  apply list_Name_eqb_eq in Names.
  apply (f_equal (@List.length Name)) in Names.
  rewrite !length_map, ctor_size in Names.
  unfold shape_width. rewrite <- Former, <- Rec, Names.
  exact (split_size _ _ _ _ Split).
Qed.

Lemma checked mode fuel fe block parts :
  Yields (CachedBlockTail.checkBlock mode fuel fe block parts)
    (fun _ => shape_width (B.toBlockShape parts) = List.length block).
Proof.
  intros s next out Run.
  destruct (CachedBlockTail.run _ _ _ _ _ _ _ _ Run) as (_ & _ & q & post & Pass & Tail).
  destruct (CachedSkelBlock.pass mode fuel fe (B.toBlockShape parts)
    (B.blockRawRec (B.toBlockShape parts)) (flushed s) q post Pass)
    as [_ [sort [Shape _]]].
  unfold CachedBlockTail.checkBlockTail in Tail.
  apply CachedDeclarationChecks.bind_run in Tail as [idx [first [_ Tail]]].
  apply CachedDeclarationChecks.bind_run in Tail as [flush [second [_ Tail]]].
  apply CachedDeclarationChecks.bind_run in Tail as [recEntries [third [Rec _]]].
  unfold CachedBlockRecCheck.genRecCheck in Rec.
  apply CachedDeclarationChecks.bind_run in Rec as [ [] [fourth [Pins _]] ].
  unfold CachedBlockRecCheck.targetRecPins in Pins.
  apply CachedDeclarationChecks.lift_run in Pins as [Pins _].
  rewrite Shape in Pins. exact (guarded _ _ Pins).
Qed.

Lemma immediate mode fuel pins fe block np :
  Yields (SourceRecordInstall.immediate mode fuel pins fe (DeclInd block np))
    (fun _ => width (DeclInd block np) = List.length block).
Proof.
  unfold SourceRecordInstall.immediate, CachedImmediate.step.
  apply CachedYields.bind. intro ignored.
  cbn [CachedImmediate.check]. unfold CachedImmediate.inductive.
  destruct (SourcePins.basisPinHit block) as [kind|] eqn:Hit.
  - intros s next post Done. exact (pinned_block block np kind Hit).
  - apply CachedYields.bind. intro guardResult.
    cbn [width]. rewrite Hit.
    destruct (B.blockParts np block) as [parts|].
    + apply checked.
    + intros s next post Done. exfalso. eapply CachedImmediate.shapeless_never. exact Done.
Qed.

Lemma declaration mode fuel pins p block np after :
  CachedInstallDriver.declStep (SourceRecordInstall.immediate mode fuel pins)
    p (DeclInd block np) = inr after ->
  width (DeclInd block np) = List.length block.
Proof.
  unfold CachedInstallDriver.declStep.
  destruct (SourcePins.andPinOk (DeclInd block np)); [|discriminate].
  destruct (CachedInstallDriver.step (SourceRecordInstall.immediate mode fuel pins)
    (CachedInstallDriver.position p) (CachedInstallDriver.environment p)
    (CachedInstallDriver.pendingChecks p) (DeclInd block np) empty)
    as [err|[[next pend] post]] eqn:Run; [discriminate|].
  intro Success. cbn [CachedInstallDriver.step] in Run.
  unfold CachedInstallDriver.keep in Run.
  apply CachedDeclarationChecks.bind_run in Run as [fe [middle [Call _]]].
  exact (immediate mode fuel pins (CachedInstallDriver.environment p) block np
    empty fe middle Call).
Qed.

Theorem installed mode fuel pins ds start p block np :
  CachedInstallDriver.install (SourceRecordInstall.immediate mode fuel pins) ds start = inr p ->
  In (DeclInd block np) ds ->
  width (DeclInd block np) = List.length block.
Proof.
  revert start. induction ds as [|d tail IH]; intros start Done Here.
  - inversion Here.
  - cbn [CachedInstallDriver.install] in Done.
    destruct (CachedInstallDriver.declStep (SourceRecordInstall.immediate mode fuel pins)
      start d) as [err|next] eqn:Step; [discriminate|].
    destruct Here as [Same|Later].
    + subst d. exact (declaration _ _ _ _ _ _ _ Step).
    + exact (IH next Done Later).
Qed.

End AguaLPendingIndSource.
Print Assumptions AguaLPendingIndSource.split_size AguaLPendingIndSource.guarded
  AguaLPendingIndSource.checked AguaLPendingIndSource.installed.
