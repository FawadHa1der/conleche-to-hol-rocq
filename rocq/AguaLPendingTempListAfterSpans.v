(** The two callers of spn_ls obtain a narrow vector from the actual
    array-144 walkers for any check_a path. Other string producers
    do not invoke spn_ls. No worker-entry bounds are used here. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLPendingLqPath AguaLPendingWorkerGraphCode AguaLPendingPersistentCode
  AguaLPendingLevelMemo AguaLPendingNameFrame AguaLProtectedArray AguaLPendingPinReadLevel
  AguaLPendingTempHandles AguaLPendingTempParamBounds AguaLPendingTempListCopy
  AguaLPendingTempListWalk AguaLPendingTempListStrings AguaLPendingTempListSources
  AguaLPendingTempListSites AguaLPendingSliceTrace
  AguaLPendingTempSliceCalls AguaLPendingParamSlpSites
  AguaCheckerSourcePart028 AguaCheckerSourcePart043 AguaCheckerSourcePart047
  AguaCheckerSourcePart048 AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLPendingLqPath AguaLPendingTempHandles.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingTempListAfterSpans.
Local Notation P := AguaCheckerSourceProgram.
Local Opaque AguaCheckerSourceProgram W U invoke exec run ld64.
Fixpoint quiet c := match c with
  | Seq a b | Ite _ a b => quiet a && quiet b
  | While _ a => quiet a
  | Call _ f _ => negb (String.eqb f "spn_ls")
  | _ => true
  end.
Section Root.
Variable fuel : nat.
Variable initial : mem.
Local Notation site := (Reach "check_a" fuel [W 0] initial).
Definition At owner n c s :=
  quiet c = true \/ AguaLPendingTempListSites.At "check_a" fuel [W 0] initial owner n c s.
Lemma enter f n fd s : lookup P f = Some fd -> At f n (body fd) s.
Proof.
  intro Find. destruct n as [|k];[right;exact I|].
  pose proof (AguaLPendingTempListSites.closed _ AguaLPendingTempListSites.checked _ _ Find) as Which.
  apply orb_true_iff in Which as [Special|Clear];
    [|right;exact (AguaLPendingTempListSites.plain _ _ _ _ _ _ _ _ Clear)].
  unfold AguaLPendingTempListSites.special in Special. apply existsb_exists in Special.
  destruct Special as (name & InNames & Match). apply String.eqb_eq in Match. subst f.
  destruct InNames as [Eq|[Eq|[Eq|[Eq|[Eq|[Eq|[]]]]]]]; subst name.
  - rewrite AguaLPendingParamSlpSites.levels_code in Find. injection Find as Eq. subst fd.
    right. exact (AguaLPendingTempListSites.recursor _ _ _ _ _ _ _).
  - rewrite AguaLPendingTempSliceCalls.sls_memo_code in Find. injection Find as Eq. subst fd.
    right. exact (AguaLPendingTempListSites.memo _ _ _ _ _ _ _).
  - rewrite AguaLPendingTempListSites.nil_code in Find. injection Find as Eq. subst fd.
    left. reflexivity.
  - rewrite AguaLPendingTempListSites.cons_code in Find. injection Find as Eq. subst fd.
    left. reflexivity.
  - rewrite AguaLPendingTempListSites.ctor_code in Find. injection Find as Eq. subst fd.
    left. reflexivity.
  - rewrite AguaLPendingTempListSites.string_code in Find. injection Find as Eq. subst fd.
    left. reflexivity.
Qed.
Lemma path owner n c s : site owner n c s -> At owner n c s.
Proof.
  intro Path. induction Path as
    [fd Lookup|owner k a b s Path IH|owner k a b s mid Path IH Prefix
    |owner k test a b s value Path IH Guard|owner k test a s Path IH Guard
    |owner k test a s mid Path IH Guard Body
    |owner k outputs f args s values fd Path IH Args Lookup].
  - exact (enter _ _ _ _ Lookup).
  - destruct IH as [Clear|Safe].
    + left. cbn [quiet] in Clear. apply andb_true_iff in Clear as [A _]. exact A.
    + right. exact (proj1 Safe).
  - destruct IH as [Clear|Safe].
    + left. cbn [quiet] in Clear. apply andb_true_iff in Clear as [_ B]. exact B.
    + right. exact (proj2 Safe mid Prefix (@First _ _ _ _ _ _ _ _ _ Path)).
  - destruct IH as [Clear|Safe].
    + left. cbn [quiet] in Clear. apply andb_true_iff in Clear as [A B].
      destruct value;assumption.
    + right. destruct value;[exact (proj1 Safe)|exact (proj2 Safe)].
  - destruct IH as [Clear|Safe];[left;exact Clear|right;exact (Safe k s)].
  - destruct IH as [Clear|Safe];[left;exact Clear|right;destruct k;[exact I|exact Safe]].
  - exact (enter _ _ _ _ Lookup).
Qed.
Theorem span owner k outputs args s vs :
  site owner (Datatypes.S k) (Call outputs "spn_ls" args) s ->
  evalArgs args s = Ok vs ->
  AguaLPendingTempListCopy.Span (heap s) (localsInit vs 0) (localsInit vs 1).
Proof.
  intros Path Args. destruct (path _ _ _ _ Path) as [Clear|Safe].
  - discriminate Clear.
  - exact (proj1 (Safe _ Args) eq_refl).
Qed.
End Root.
End AguaLPendingTempListAfterSpans.
Print Assumptions AguaLPendingTempListAfterSpans.span.
