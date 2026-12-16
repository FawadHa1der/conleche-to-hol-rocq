(** Establish child visibility on persistent pushes from any of the
    three guard decoders. No closed history premise is used.
    Adapted from AguaLPendingPinLevelChildren. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaSchemas AguaLArenaGrowHash AguaLArenaWordInternCode
  AguaLArenaPackedInternCode AguaLArenaPairLevelInternCode
  AguaLArenaLevelGraph AguaLArenaLevelStores AguaLArenaBinaryLevelObservation
  AguaLArenaNameLevelInvariant
  AguaLPendingPinLiteral AguaLPendingPinPushes AguaLPendingGraphState
  AguaLPendingPinTargets AguaLPendingRomTrees AguaLPendingPinWatch
  AguaLPendingRomReadLevel AguaLPendingRomLevelPath
  AguaLPendingPinLevelPath AguaLPendingPinReadLevel AguaLPendingLqPath
  AguaLPendingPinChildren AguaCheckerSourceProgram AguaLPendingPinAnon AguaLPendingPinSucc
  AguaLPendingPinBinary AguaLPendingLevelSucc AguaLPendingLevelMax AguaLPendingLevelIMax.
Import ListNotations AguaLPendingLqPath X64Words AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaSchemas AguaLArenaGrowHash AguaLArenaWordInternCode
  AguaLArenaPackedInternCode AguaLArenaPairLevelInternCode
  AguaLArenaLevelGraph AguaLArenaLevelStores AguaLArenaBinaryLevelObservation
  AguaLArenaNameLevelInvariant
  AguaLPendingPinLiteral AguaLPendingPinPushes AguaLPendingGraphState
  AguaLPendingPinTargets AguaLPendingRomTrees AguaLPendingPinWatch
  AguaLPendingRomReadLevel AguaLPendingRomLevelPath.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingRomLevelChildren.
Local Notation P := AguaCheckerSourceProgram.
Local Notation called := AguaLPendingPinReadLevel.called.
Local Notation code := AguaLPendingPinReadLevel.code.

Local Opaque AguaCheckerSourceProgram invoke exec U W add.

Lemma word_read k s mid :
  Value (heap s) (locals s 0) ->
  step P (exec P k) (wordFindCall "succ_find" (W 0)) s = Ok (Normal,mid) ->
  Value (heap mid) (locals mid 0).
Proof.
  intros (g & R & H) Find. unfold wordFindCall in Find.
  destruct (called _ _ _ _ _ _ Find) as (xs & vs & u & _ & Run & Last). subst mid.
  exists g. split.
  - rewrite setLocs_heap. exact (keep_ready _ _ _ (keep k "succ_find" xs s vs u eq_refl Run) R).
  - change (Has g (locals u 0)). rewrite (@invoke_locals _ _ _ _ _ _ _ Run). exact H.
Qed.

Lemma pair_read k find s mid :
  quiet find = true -> Pair (heap s) (locals s 0) (locals s 1) ->
  step P (exec P k) (packedFindCall find (W 0)) s = Ok (Normal,mid) ->
  Pair (heap mid) (locals mid 0) (locals mid 1).
Proof.
  intros Accepted (g & R & H) Find. unfold packedFindCall in Find.
  destruct (called _ _ _ _ _ _ Find) as (xs & vs & u & _ & Run & Last). subst mid.
  exists g. split.
  - rewrite setLocs_heap. exact (keep_ready _ _ _ (keep k find xs s vs u Accepted Run) R).
  - change (Has g (locals u 0) /\ Has g (locals u 1)).
    rewrite (@invoke_locals _ _ _ _ _ _ _ Run). exact H.
Qed.

Lemma intern_succ k pb sb s : Value (heap s) (locals s 0) ->
  Scope k (wordInternBody "succ_find" "succ_push" pb sb) s.
Proof.
  intro Child. split; [exact I|]. intros start Init.
  change (Ok (Normal,setLoc s 1 (fnvWord (locals s 0))) = Ok (Normal,start)) in Init.
  injection Init as SameState. subst start.
  split; [apply trivial_scope;reflexivity|]. intros mid Find.
  pose proof (word_read k (setLoc s 1 (fnvWord (locals s 0))) mid Child Find) as A.
  split; [apply trivial_scope;reflexivity|]. intros ready Hit.
  unfold wordHit in Hit. pose proof (AguaLPendingPinLevelPath.bypass _ _ _ _ _ Hit eq_refl) as Back. subst ready.
  split.
  { split; [|exact I].
    split; [apply trivial_scope;reflexivity|]. intros q _.
    split; [apply trivial_scope;reflexivity|]. intros r _.
    split; [|intros;exact I].
    intros vs Args. apply Unary. intros a j Equal. subst vs.
    cbn [evalArgs evalE bind] in Args.
    pose proof (f_equal (fun res => match res with Ok l => hd (W 0) l | Error _ => W 0 end)
      Args) as Bad.
    exact (False_rect _ (AguaLPendingPinAnon.one_ne_zero Bad)). }
  intros after Branch. pose proof (AguaLPendingPinLevelPath.bypass _ _ _ _ _ Branch eq_refl) as Back. subst after.
  split; [|intros;exact I]. intros vs Args. apply Unary. intros a j Equal. subst vs.
  cbn [evalArgs evalE bind] in Args. injection Args as Key Slot. subst a. exact A.
Qed.

Lemma intern_pair k find push pb sb s :
  quiet find = true -> AguaLPendingPinLevelPath.pairPush push -> Pair (heap s) (locals s 0) (locals s 1) ->
  Scope k (pairLevelInternBody find push pb sb) s.
Proof.
  intros Quiet TargetName Children. split; [exact I|]. intros start Init.
  change (Ok (Normal,setLoc s 2 (fnvPair (locals s 0) (locals s 1))) = Ok (Normal,start)) in Init.
  injection Init as SameState. subst start.
  split; [apply trivial_scope;reflexivity|]. intros next Check.
  unfold packedGuard in Check. pose proof (AguaLPendingPinLevelPath.bypass _ _ _ _ _ Check eq_refl) as Back. subst next.
  assert (Passive : AguaLPendingPinLevelPath.passive find = true) by (unfold AguaLPendingPinLevelPath.passive;rewrite Quiet;reflexivity).
  split; [apply trivial_scope;exact Passive|]. intros mid Find.
  pose proof (pair_read k find (setLoc s 2 (fnvPair (locals s 0) (locals s 1))) mid
    Quiet Children Find) as AB.
  split; [apply trivial_scope;reflexivity|]. intros ready Hit.
  unfold packedHit in Hit. pose proof (AguaLPendingPinLevelPath.bypass _ _ _ _ _ Hit eq_refl) as Back. subst ready.
  split.
  { split; [|exact I].
    split; [apply trivial_scope;exact Passive|]. intros q _.
    split; [apply trivial_scope;reflexivity|]. intros r _.
    split; [|intros;exact I].
    intros vs Args. apply BinaryPush; [exact TargetName|]. intros a b j Equal. subst vs.
    cbn [evalArgs evalE bind] in Args.
    pose proof (f_equal (fun res => match res with Ok l => hd (W 0) l | Error _ => W 0 end)
      Args) as Bad.
    exact (False_rect _ (AguaLPendingPinAnon.one_ne_zero Bad)). }
  intros after Branch. pose proof (AguaLPendingPinLevelPath.bypass _ _ _ _ _ Branch eq_refl) as Back. subst after.
  split; [|intros;exact I]. intros vs Args. apply BinaryPush; [exact TargetName|].
  intros a b j Equal. subst vs.
  cbn [evalArgs evalE bind] in Args. injection Args as Key1 Key2 Slot. subst a b. exact AB.
Qed.

Theorem support : Bodies.
Proof.
  intros f fd k m xs Condition Lookup.
  destruct Condition as [f m xs Safe|f m xs Yes LiveNow|m xs LiveNow|m a Child|
    f m a b Name Children|m xs _|f m xs Name _].
  - apply trivial_scope. apply (proj1 (AguaLPendingPinLevelPath.classify _ AguaLPendingPinLevelPath.classified _ _ Lookup)).
    rewrite Safe. reflexivity.
  - apply live_scope.
    + exact (proj2 (AguaLPendingPinLevelPath.classify _ AguaLPendingPinLevelPath.classified _ _ Lookup) Yes).
    + apply (AguaLPendingPinWatch.closed P true (verified true) _ _ Lookup).
      unfold free. apply orb_true_iff. right. exact Yes.
    + exact LiveNow.
  - rewrite code in Lookup. injection Lookup as SameDecl. subst fd.
    apply rom. exact LiveNow.
  - rewrite AguaLPendingLevelSucc.intern_code in Lookup. injection Lookup as SameDecl. subst fd.
    apply intern_succ. exact Child.
  - destruct Name as [Name|Name]; subst f.
    + rewrite AguaLPendingLevelMax.intern_code in Lookup. injection Lookup as SameDecl. subst fd.
      eapply intern_pair; [reflexivity|left;reflexivity|exact Children].
    + rewrite AguaLPendingLevelIMax.intern_code in Lookup. injection Lookup as SameDecl. subst fd.
      eapply intern_pair; [reflexivity|right;reflexivity|exact Children].
  - apply trivial_scope. apply (proj1 (AguaLPendingPinLevelPath.classify _ AguaLPendingPinLevelPath.classified _ _ Lookup)). reflexivity.
  - apply trivial_scope. apply (proj1 (AguaLPendingPinLevelPath.classify _ AguaLPendingPinLevelPath.classified _ _ Lookup)).
    destruct Name as [Name|Name]; subst f; reflexivity.
Qed.

Lemma unary_args f m xs : Guard f m xs -> f = "succ_push" ->
  forall a j, xs = [W 0;a;j] -> Value m a.
Proof.
  intros G Name. destruct G as [f m xs Safe|f m xs Yes _|m xs _|m a _|
    f m a b Which _|m xs Good|f m xs Which _].
  - subst f. discriminate Safe.
  - subst f. discriminate Yes.
  - discriminate Name.
  - discriminate Name.
  - subst f. destruct Which as [Bad|Bad]; discriminate Bad.
  - exact Good.
  - subst f. destruct Which as [Bad|Bad]; discriminate Bad.
Qed.

Lemma pair_args f m xs : Guard f m xs -> AguaLPendingPinLevelPath.pairPush f ->
  forall a b j, xs = [W 0;a;b;j] -> Pair m a b.
Proof.
  intros G Name. destruct G as [f m xs Safe|f m xs Yes _|m xs _|m a _|
    f m a b Which _|m xs _|f m xs _ Good].
  - destruct Name as [Name|Name]; subst f; discriminate Safe.
  - destruct Name as [Name|Name]; subst f; discriminate Yes.
  - destruct Name as [Bad|Bad]; discriminate Bad.
  - destruct Name as [Bad|Bad]; discriminate Bad.
  - destruct Name as [Name|Name]; subst f; destruct Which as [Bad|Bad]; discriminate Bad.
  - destruct Name as [Bad|Bad]; discriminate Bad.
  - exact Good.
Qed.

Lemma initial root m args :
  (root = "rom_name" \/ root = "rom_level" \/ root = "rom_expr") ->
  Live m -> Guard root m args.
Proof.
  intros [->|[->| ->]] Here.
  - exact (Other "rom_name" m args eq_refl).
  - exact (Level m args Here).
  - exact (Reader "rom_expr" m args eq_refl Here).
Qed.

Theorem children root fuel actual m owner k outputs c args s tail y :
  Guard root m actual ->
  Reach root fuel actual m owner (Datatypes.S k) (Call outputs (procedure c) args) s ->
  evalArgs args s = Ok (W 0 :: tail) ->
  Observed y (heap s) -> AguaLPendingPinChildren.Children c y tail.
Proof.
  intros Start Path Args Before.
  pose proof (AguaLPendingRomLevelPath.restrict _ _ _ _ _ _ _ _ support Start Path _ Args) as Good.
  pose proof (invariant_levels _ _ _ (proj1 Before)) as Stores.
  destruct c; try exact I.
  - intros a j Shape. subst tail.
    exact (visible _ _ _ Stores (unary_args _ _ _ Good eq_refl a j eq_refl)).
  - intros a b j Shape. subst tail.
    destruct (pair_args _ _ _ Good (or_introl eq_refl) a b j eq_refl)
      as (g & ReadyG & A & B).
    split; apply (visible _ _ _ Stores); exists g.
    + exact (conj ReadyG A).
    + exact (conj ReadyG B).
  - intros a b j Shape. subst tail.
    destruct (pair_args _ _ _ Good (or_intror eq_refl) a b j eq_refl)
      as (g & ReadyG & A & B).
    split; apply (visible _ _ _ Stores); exists g.
    + exact (conj ReadyG A).
    + exact (conj ReadyG B).
Qed.

End AguaLPendingRomLevelChildren.
Print Assumptions AguaLPendingRomLevelChildren.support AguaLPendingRomLevelChildren.initial
  AguaLPendingRomLevelChildren.children.
