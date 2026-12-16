(** Check all ordinary bodies against the key and result invariant.
    The two inquiry roots need no caller-supplied return contract. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLArenaSchemas
  AguaLPendingGraphState AguaLPendingLqPath AguaLPendingWorkerGraphCode
  AguaLPendingWorkerGraphFlow AguaLPendingWorkerGraphEffects
  AguaLPendingWorkerInternerFrame AguaLPendingWorkerPoolFrame AguaLPendingPinFootprint
  AguaLPendingWorkerLevelRead AguaLPendingWorkerLevelSites AguaLPendingWorkerLeafEffects
  AguaLPendingMissEffects AguaLPendingExprRows AguaLPendingExprFlow AguaLPendingExprKeys
  AguaLPendingChildRead AguaLPendingChildScope AguaLPendingChildFlow
  AguaLPendingChildLevelSites AguaLPendingKeyScope AguaLPendingKeyProducers
  AguaLPendingKeyInference AguaLPendingMemoSortHits
  AguaCheckerSourceProgram AguaCheckerSourcePart023.
Import ListNotations X64Words AguaL AguaLStage AguaLArenaSchemas
  AguaLPendingGraphState AguaLPendingLqPath AguaLPendingWorkerGraphCode
  AguaLPendingWorkerGraphFlow AguaLPendingWorkerGraphEffects.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingKeyEntry.
Local Notation P := AguaCheckerSourceProgram.
Module K := AguaLPendingKeyScope.
Module C := AguaLPendingChildRead.
Module D := AguaLPendingChildScope.
Module I := AguaLPendingWorkerInternerFrame.
Module B := AguaLPendingKeyInference.
Module J := AguaLPendingKeyProducers.
Module L := AguaLPendingChildLevelSites.
Local Opaque AguaCheckerSourceProgram W U exec invoke.

Lemma enter f n fd s :
  ordinary f = true -> lookup P f = Some fd -> C.Good (heap s) ->
  K.At f n (body fd) s (K.Tail f) (K.Tail f).
Proof.
  intros Active Find Before. destruct n as [|k];[exact I|].
  pose proof (proj1 (K.closed _ K.checked _ _ Find) Active) as Which.
  apply orb_true_iff in Which as [Special|Trivial].
  2: { apply andb_true_iff in Trivial as [No Clear]. apply negb_true_iff in No.
       exact (K.free _ _ _ _ _ _ No Clear (fun _ => No) (fun _ => No)). }
  unfold K.special in Special. apply existsb_exists in Special.
  destruct Special as (name & InNames & Match). apply String.eqb_eq in Match. subst f.
  destruct InNames as [Eq|[Eq|[Eq|[Eq|[Eq|[Eq|[Eq|[Eq|[Eq|[]]]]]]]]]]; subst name.
  - rewrite L.body_code in Find. injection Find as Eq. subst fd.
    cbn [K.At body AguaCheckerSourceFn0757]. apply B.inference;reflexivity.
  - rewrite L.io_code in Find. injection Find as Eq. subst fd.
    cbn [K.At body AguaCheckerSourceFn0758]. apply B.inference;reflexivity.
  - rewrite L.forall_code in Find. injection Find as Eq. subst fd. exact (B.forall_io k s).
  - rewrite L.pis_code in Find. injection Find as Eq. subst fd. exact (B.pis k s).
  - rewrite J.lp_code in Find. injection Find as Eq. subst fd. exact (J.lp k s).
  - rewrite AguaLPendingWorkerLevelSites.str_code in Find.
    injection Find as Eq. subst fd. exact (J.str k s Before).
  - rewrite AguaLPendingWorkerLevelRead.code in Find.
    injection Find as Eq. subst fd. exact (J.level k s).
  - rewrite J.sub_code in Find. injection Find as Eq. subst fd. exact (J.sub k s).
  - rewrite AguaLPendingMemoSortHits.code in Find. injection Find as Eq. subst fd. exact (J.memo k s).
Qed.

(** Require the local key argument only for this call. The child
    proof supplies the graph effect without an assumption on keys. *)
Lemma leaf_post root fuel actual initial owner k outputs f args s values replies t :
  AguaLPendingWorkerLeafEffects.Pools root fuel actual initial ->
  leaf f = true ->
  Reach root fuel actual initial owner (Datatypes.S k) (Call outputs f args) s ->
  evalArgs args s = Ok values ->
  invoke P (exec P k) f values s = Ok (replies,t) ->
  D.At owner (Datatypes.S k) (Call outputs f args) s ->
  K.Arg f args s -> C.Good (heap s) -> C.Post (heap s) (heap t).
Proof.
  intros Allocate Select Path Args Call Scope Key [Sorts [y Seen]].
  pose proof (AguaLPendingChildFlow.effect _ _ _ _ Allocate _ _ _ _ _ _ _ _ _
    Select Path Args Call Scope) as More.
  split;[|exact More]. pose proof (More y Seen) as After. split.
  - unfold leaf in Select. apply orb_true_iff in Select as [Main|Other].
    + destruct (I.cover _ Main) as (c & Good & Equal). subst f.
      destruct (AguaLPendingPinFootprint.cases c CSort) as [Same|Different].
      * subst c. pose proof (I.size CSort _ _ _ _ _ _ _ _ _ _ Path Args) as Size.
        destruct values as [|key [|next tail]];try discriminate Size.
        destruct After as (z & End & Growth). intros u i x At.
        apply (AguaLPendingMissEffects.grow _ _ _ _ _ Seen End Growth).
        destruct (AguaLPendingExprKeys.intern _ _ _ _ _ Call _ _ _ At) as [Old|Eq].
        -- exact (Sorts _ _ _ Old).
        -- subst x. exact (Key eq_refl _ Args).
      * exact (AguaLPendingExprFlow.framed _ _ y
          (AguaLPendingPinFootprint.other _ _ _ _ (I.frame _ _ _ _ _ _ Good Call) Different)
          Seen After Sorts).
    + exact (AguaLPendingExprFlow.framed _ _ y
        (proj1 (AguaLPendingWorkerPoolFrame.frame _ _ _ _ _ _ Other Call) CSort eq_refl)
        Seen After Sorts).
  - destruct After as (z & End & _). exists z. exact End.
Qed.
End AguaLPendingKeyEntry.
Print Assumptions AguaLPendingKeyEntry.enter AguaLPendingKeyEntry.leaf_post.
