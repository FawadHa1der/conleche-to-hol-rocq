(** Recover the level denotation from a checked sort record. The
    ensure_sort call reads the returned heap, after its recursive whnf. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith.
From ConLeche Require Import Syntax X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads
  AguaLArenaLevelGraph AguaLArenaLevelStores AguaLArenaLevelPhysicalNodes
  AguaLArenaLevelDenotation AguaLArenaLevelDenotationProof AguaLArenaLevelSyntax
  AguaLArenaNameMemorySyntax AguaLArenaNameLevelInvariant AguaLArenaPhysicalLevelDenotation
  AguaLPendingRomTrees AguaLPendingWorkerLevelSites AguaLPendingGraphState
  AguaLPendingWorkerGraphFlow AguaLPendingWorkerGraphEffects AguaLPendingWorkerLeafEffects
  AguaLPendingMissEffects AguaLPendingExprRows AguaLPendingPinReadLevel
  AguaCheckerSourcePart014 AguaCheckerSourceProgram.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads
  AguaLArenaLevelGraph AguaLArenaLevelStores AguaLArenaLevelPhysicalNodes
  AguaLArenaLevelDenotation AguaLArenaLevelDenotationProof AguaLArenaLevelSyntax
  AguaLArenaNameMemorySyntax AguaLArenaNameLevelInvariant AguaLArenaPhysicalLevelDenotation
  AguaLPendingRomTrees AguaLPendingGraphState AguaLPendingWorkerGraphFlow
  AguaLPendingWorkerGraphEffects.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingChildRead.
Local Notation P := AguaCheckerSourceProgram.
Module R := AguaLPendingExprRows.
Module E := AguaLPendingWorkerLeafEffects.

Definition Good m := R.Sorts m /\ exists y, Observed y m.
Definition Post m t := Good t /\ forall y, Observed y m -> Advance y t.
Lemma identity m : Good m -> Post m m.
Proof. intro Start. split;[exact Start|intros y H;exact (stay _ _ H)]. Qed.
Lemma chain m t w : Post m t -> Post t w -> Post m w.
Proof.
  intros [_ First] [Final Rest]. split;[exact Final|]. intros y H.
  destruct (First y H) as (z & Seen & More).
  exact (prior _ _ _ More (Rest z Seen)).
Qed.
Lemma preserve m t x : Good m -> Post m t -> Readable m x -> Readable t x.
Proof.
  intros [_ [y Start]] [_ Next] Read.
  destruct (Next y Start) as (z & Seen & More).
  exact (AguaLPendingMissEffects.grow _ _ _ _ _ Start Seen More Read).
Qed.

(** Forgetting the decoded name still gives an actual finite tree, so
    imax_value can be applied without assuming well-founded scratch rows. *)
Lemma erase N names g h a : LevelDenotes N names g h a -> Has g h.
Proof.
  intro Tree. induction Tree as
    [h d View|h d u a View A IHA|h d u v a b View A IHA B IHB
    |h d u v a b View A IHA B IHB|h d n a View Name].
  - exists TreeZero. exact (denotes_zero _ _ _ _ _ View).
  - destruct IHA as [x X]. exists (TreeSucc x). exact (denotes_succ _ _ _ _ _ _ _ View X).
  - destruct IHA as [x X], IHB as [y Y]. exists (TreeMax x y).
    exact (denotes_max _ _ _ _ _ _ _ _ _ View X Y).
  - destruct IHA as [x X], IHB as [y Y]. exists (TreeIMax x y).
    exact (denotes_imax _ _ _ _ _ _ _ _ _ View X Y).
  - exists (TreeParam n). exact (denotes_param word (@Some word) g h d n n View eq_refl).
Qed.
Local Opaque AguaCheckerSourceProgram U W ld64 invoke exec run physicalLevelView.
Lemma tree g m x : Ready g m -> Readable m x -> Has g x.
Proof.
  intros [_ Stores] (nf & lf & u & Read).
  rewrite (physical_level_syntax_readback _ _ _ Stores) in Read.
  unfold denoteSyntaxLevel in Read.
  destruct (denoteLevel Syntax.Name (denoteMemorySyntaxName m nf) g lf x)
    as [level|] eqn:Term;[|discriminate].
  exact (erase _ _ _ _ _ (denote_level_sound _ _ _ _ _ _ Term)).
Qed.
Lemma ready m : Good m -> exists g, Ready g m.
Proof.
  intros [_ [y [[_ Stores Inv] _]]]. exists (lg y). exact (conj Inv Stores).
Qed.
Lemma physical m x : Good m -> Readable m x -> E.Present m x.
Proof.
  intros Start Read. destruct (ready _ Start) as [g Built].
  exact (AguaLPendingWorkerLevelSites.physical _ _ _ Built (tree _ _ _ Built Read)).
Qed.

Lemma code : lookup P "ensure_sort" = Some AguaCheckerSourceFn0449.
Proof. reflexivity. Qed.
Lemma guard k test reason tail s r t :
  step P (exec P k) (Seq (Ite test (Stop (Const reason)) Skip) tail) s = Ok (r,t) ->
  step P (exec P k) tail s = Ok (r,t).
Proof.
  intro Run. cbn [step evalE] in Run.
  destruct (evalC test s) as [[|]|err];cbn [bind] in Run;[discriminate|exact Run|discriminate].
Qed.
Lemma ensure k args s vs t :
  invoke P (exec P k) "ensure_sort" args s = Ok (vs,t) ->
  exists u i, R.Row (heap t) u i (hd (W 0) vs).
Proof.
  intro Call. destruct (@invoke_body _ _ _ _ _ _ _ _ code Call)
    as (flag & last & Work & Values & Final).
  destruct k as [|k]; [rewrite exec_zero in Work;discriminate|].
  rewrite exec_unroll in Work. cbn [body AguaCheckerSourceFn0449] in Work.
  destruct (AguaLPendingPinReadLevel.after _ _ _ _ _ _ _ _ Work) as (mid & _ & Test).
  pose proof (guard _ _ _ _ _ _ _ Test) as Tail.
  destruct (R.assign _ _ _ _ _ _ _ Tail) as (u & TierRead & Next).
  change (Ok (R.Tier (locals mid 4)) = Ok u) in TierRead.
  injection TierRead as Eq. subst u.
  destruct (R.assign _ _ _ _ _ _ _ Next) as (i & _ & Bound).
  destruct (R.guard _ _ _ _ _ _ Bound) as [Open Check].
  destruct (R.guard _ _ _ _ _ _ Check) as [Count Load].
  cbn [step evalArgs evalE bind] in Load.
  destruct (bind_ok Load) as [fields [Get End]].
  destruct (bind_ok Get) as [x [Read Done]].
  cbn [bind] in Done. injection Done as E. subst fields.
  injection End as Value Same. subst flag last vs t.
  exists (R.Tier (locals mid 4)),i. exact (R.row (heap mid) (locals mid 4) i x Open Count Read).
Qed.
End AguaLPendingChildRead.
Print Assumptions AguaLPendingChildRead.tree AguaLPendingChildRead.ensure.
