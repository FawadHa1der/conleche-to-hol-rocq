(** Produce the unique ordered sequence of rich pending records attached
    to the observed staged queue. Its declaration positions and visibility
    words are the original ones. This result concerns the data supplied
    to the workers, not the outcome of a kernel check. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import Syntax X64Words AguaL AguaLEnvRec
  AguaLPreparedSourceRows AguaLFrontAllFileFast AguaLPendingDecode
  AguaLPendingLinked AguaLPendingSyntax AguaLPendingOriginFold
  AguaLPendingPhaseB AguaLPendingDecodedCalls
  SourceCheckerSplit CachedPending.
Import ListNotations X64Words AguaL AguaLEnvRec AguaLPreparedSourceRows
  AguaLFrontAllFileFast AguaLPendingDecode AguaLPendingLinked AguaLPendingSyntax
  AguaLPendingOriginFold AguaLPendingPhaseB AguaLPendingDecodedCalls.
Open Scope nat_scope.
Unset Implicit Arguments.
Module AguaLPendingRichQueue.
Local Opaque preparedDecls U W decPend.

Definition rich_kind vk :=
  match vk with
  | Defn => SourceCheckerSplit.DefinitionValue
  | Thm => SourceCheckerSplit.TheoremValue
  | OpaqueValue => SourceCheckerSplit.OpaqueValue
  end.

Definition from_declaration d :=
  match d with
  | DeclDefn h e _ => Some (SourceCheckerSplit.mkValueGroup SourceCheckerSplit.DefinitionValue h e)
  | DeclThm h e => Some (SourceCheckerSplit.mkValueGroup SourceCheckerSplit.TheoremValue h e)
  | DeclOpaque h e => Some (SourceCheckerSplit.mkValueGroup SourceCheckerSplit.OpaqueValue h e)
  | _ => None
  end.

Lemma represented levels m group raw d :
  represents levels m group raw d ->
  exists g, from_declaration d = Some g /\
    SourceCheckerSplit.kind g = rich_kind (vgKind group).
Proof.
  intros (header & body & h & e & _ & _ & _ & _ & _ & _ & Same).
  exists (SourceCheckerSplit.mkValueGroup (rich_kind (vgKind group)) h e).
  split; [|reflexivity].
  destruct (vgKind group); cbn [same_form] in Same.
  - destruct Same as (hint & _ & ->). reflexivity.
  - destruct Same as [_ ->]. reflexivity.
  - destruct Same as [_ ->]. reflexivity.
Qed.

Definition at_position ds pc entry :=
  exists d g, nth_error ds (pos pc) = Some d /\
    from_declaration d = Some g /\
    SourceCheckerSplit.kind g = rich_kind (vgKind (vg pc)) /\
    entry = CachedPending.mkPending g (pos pc) (vis pc).

Definition aligned ds queue records :=
  List.length records = List.length queue /\
  forall j, j < List.length queue ->
    exists entry, nth_error records j = Some entry /\
      at_position ds (nth j queue defaultPending) entry.

Lemma build ds queue :
  (forall j, j < List.length queue ->
    exists entry, at_position ds (nth j queue defaultPending) entry) ->
  exists records, aligned ds queue records.
Proof.
  induction queue as [|pc tail IH]; intro All.
  - exists []. split; [reflexivity|]. intros j Inside. inversion Inside.
  - destruct (All 0 ltac:(cbn [List.length]; lia)) as [first Head].
    destruct (IH (fun j H => All (Datatypes.S j) (proj1 (Nat.succ_lt_mono _ _) H)))
      as (records & Len & Each).
    exists (first::records). split; [cbn [List.length]; rewrite Len; reflexivity|].
    intros [|j] Inside.
    + exists first. exact (conj eq_refl Head).
    + cbn [List.length] in Inside. exact (Each j (proj2 (Nat.succ_lt_mono _ _) Inside)).
Qed.

Lemma aligned_unique ds queue xs ys :
  aligned ds queue xs -> aligned ds queue ys -> xs = ys.
Proof.
  intros [X Left] [Y Right].
  revert xs ys X Left Y Right.
  induction queue as [|pc tail IH]; intros [|x xs] [|y ys] X Left Y Right;
    cbn [List.length] in X, Y; try discriminate; try reflexivity.
  destruct (Left 0 ltac:(cbn [List.length]; lia))
    as (a & A & d & g & D & G & _ & Which).
  destruct (Right 0 ltac:(cbn [List.length]; lia))
    as (b & B & d' & g' & D' & G' & _ & Which').
  cbn [nth_error] in A, B. injection A as AX. injection B as BY.
  rewrite D in D'. injection D' as Declaration. subst d'.
  rewrite G in G'. injection G' as Group. subst g'.
  assert (Same : x = y) by (rewrite AX, BY, Which, Which'; reflexivity).
  rewrite <- Same. f_equal. apply IH.
  - lia.
  - intros j H. exact (Left (Datatypes.S j) (proj1 (Nat.succ_lt_mono _ _) H)).
  - lia.
  - intros j H. exact (Right (Datatypes.S j) (proj1 (Nat.succ_lt_mono _ _) H)).
Qed.

Theorem translate input m count queue :
  QueueSyntax input m count queue ->
  exists user, Parsed input user /\
    exists! records, aligned (preparedDecls user) queue records.
Proof.
  intros (user & levels & start & raw & Parse & Rows & Flag & Len & Each).
  exists user. split; [exact Parse|].
  assert (Point : forall j, j < List.length queue ->
      exists entry, at_position (preparedDecls user) (nth j queue defaultPending) entry).
  { intros j Inside. pose proof (Each j Inside) as At. cbv beta zeta in At.
    destruct At as (d & declaration & g & v & _ & D & _ & _ & Read & _).
    destruct (represented _ _ _ _ _ Read) as (value & Value & Kind).
    exists (CachedPending.mkPending value (pos (nth j queue defaultPending))
      (vis (nth j queue defaultPending))),d,value.
    exact (conj D (conj Value (conj Kind eq_refl))). }
  destruct (build _ _ Point) as [records Aligned].
  exists records. split; [exact Aligned|].
  intros other Other. exact (aligned_unique _ _ _ _ Aligned Other).
Qed.

(** This last lemma exposes the unresolved semantic step precisely
    for corresponding records at executed calls. *)
Theorem walk input m count queue last user records mode fe :
  QueueSyntax input m count queue -> PendingRun m count last ->
  aligned (preparedDecls user) queue records ->
  (forall j pc entry, j < List.length queue ->
    nth_error queue j = Some pc -> nth_error records j = Some entry ->
    at_position (preparedDecls user) pc entry ->
    DecodedCall m j pc -> CachedPending.fresh mode fe entry = inr tt) ->
  CachedPending.walk mode fe records = inr tt.
Proof.
  intros (parsed & levels & start & raw & Parse & Rows & Flag & Count & Each)
    Run [Len All] Step.
  apply (proj2 (CachedPending.walk_success records mode fe)).
  apply Forall_forall. intros entry Member.
  destruct (@In_nth_error _ _ _ Member) as [j Found].
  assert (Inside : j < List.length queue).
  { rewrite <- Len. apply nth_error_Some. rewrite Found. discriminate. }
  destruct (All j Inside) as (r & At & Aligned).
  rewrite Found in At. injection At as Same. subst r.
  pose proof (Each j Inside) as Here. cbv beta zeta in Here.
  destruct Here as (d & declaration & g & v & _ & _ & _ & _ & _ & _ & _ & _ & _ & Call).
  apply (proj1 (CachedPending.fresh_success mode fe entry)).
  exact (Step j _ entry Inside (nth_error_nth' queue defaultPending Inside)
    Found Aligned (Call last Run)).
Qed.
End AguaLPendingRichQueue.
Print Assumptions AguaLPendingRichQueue.translate.
Print Assumptions AguaLPendingRichQueue.walk.
