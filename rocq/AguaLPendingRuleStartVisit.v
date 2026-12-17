(** Only the EREC cells and the six stamp/pointer banks participate in
    rule selection. Transport them from the handoff, through every
    completed check_pending call, scratch_enter and the IW reset. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat Arith.Wf_nat
  ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaSlots
  AguaLArenaSchemaArrays AguaLArenaStoreReadFrame AguaCheckerSourceProgram
  AguaLProtectedArray AguaLIwReset AguaLIwResetGraph AguaLPendingVisits
  AguaLPendingRange AguaLPendingPhaseB AguaLPendingPool AguaLPendingNameFrame
  AguaLPendingNameFields AguaLPendingTempRuleRows.
Import ListNotations X64Words AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaSlots
  AguaLArenaSchemaArrays AguaLArenaStoreReadFrame
  AguaLProtectedArray AguaLIwReset AguaLPendingVisits AguaLPendingRange
  AguaLPendingPhaseB AguaLPendingTempRuleRows.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingRuleStartVisit.
Local Notation P := AguaCheckerSourceProgram.

Definition watch := 136%nat :: AguaLPendingNameFrame.banks.
Definition Frame m t := forall a, In a watch -> words t (tier0 a) = words m (tier0 a).
Definition safe c := forallb (fun a => arraySafeb a AguaLPendingPool.allowed c) watch.
Definition policy (p:program) :=
  forallb (fun e => negb (AguaLPendingPool.allowed (fst e)) || safe (body (snd e))) p.
Lemma verified : policy P = true.
Proof. vm_compute;reflexivity. Qed.
Lemma closed p : policy p = true -> forall f fd,
  AguaLPendingPool.allowed f = true -> lookup p f = Some fd -> safe (body fd) = true.
Proof.
  induction p as [|[g d] rest IH];intros All f fd Good At;[discriminate|].
  cbn [policy forallb fst snd] in All. apply andb_true_iff in All as [Head Tail].
  cbn [lookup] in At. destruct (String.eqb f g) eqn:E.
  - apply String.eqb_eq in E. subst g. injection At as Same. subst fd.
    rewrite Good in Head. exact Head.
  - exact (IH Tail _ _ Good At).
Qed.
Local Opaque AguaCheckerSourceProgram invoke exec W U iwResetMemory.

Lemma array_closed a : In a watch -> ArrayClosed a AguaLPendingPool.allowed P.
Proof.
  intros Member f fd Good At. pose proof (closed _ verified _ _ Good At) as All.
  unfold safe in All.
  rewrite forallb_forall in All. exact (All a Member).
Qed.
Lemma compose m t z : Frame m t -> Frame t z -> Frame m z.
Proof. intros F G a Watched. now rewrite (G a Watched), (F a Watched). Qed.
Lemma call k f args s vs t :
  AguaLPendingPool.allowed f = true ->
  invoke P (exec P k) f args s = Ok (vs,t) -> Frame (heap s) (heap t).
Proof.
  intros Allowed Run a Watched.
  exact (call_array_preserved a AguaLPendingPool.allowed P k f args s vs t
    (array_closed _ Watched) Allowed Run (tier0 a) eq_refl).
Qed.
Lemma ordered tag lo hi initial final :
  Ordered tag lo hi initial final -> Frame initial final.
Proof.
  intro Order. induction Order as [i m|
    i limit initial fuel start returned middle final Before Small Heap Item Tail IH].
  - intros a Watched. reflexivity.
  - rewrite <- Heap. exact (compose _ _ _ (call _ _ _ _ _ _ AguaLPendingPool.check Item) IH).
Qed.
Lemma pending m n : Frame m (heap (pendingState m n)).
Proof.
  intros a Watched. cbn [watch AguaLPendingNameFrame.banks List.In] in Watched.
  unfold pendingState. destruct (X64Words.eqb (globals m 10) (W 0));
    repeat destruct Watched as [<-|Watched]; try contradiction; reflexivity.
Qed.
Lemma reset m : Frame m (iwResetMemory m).
Proof.
  intros a Watched. apply AguaLIwResetGraph.arrays.
  cbn [watch AguaLPendingNameFrame.banks List.In] in Watched.
  repeat destruct Watched as [<-|Watched]; try contradiction; discriminate.
Qed.
Lemma visit m count last j pc v g k s t :
  Visit m count last j pc v g k s t -> Frame m (iwResetMemory (heap s)).
Proof.
  intros (tag & start & middle & evs & entered & dvs & dropped &
    _ & Prefix & _ & Enter & _ & _ & Place & _).
  rewrite Place. change (Frame m (iwResetMemory (heap entered))).
  pose proof (compose _ _ _ (pending m count) (ordered _ _ _ _ _ Prefix)) as Prior.
  exact (compose _ _ _ Prior (compose _ _ _
    (call _ _ _ _ _ _ AguaLPendingPool.enter Enter) (reset _))).
Qed.
Lemma load m t a i : Frame m t -> In a watch -> ld64 t (tier0 a) i = ld64 m (tier0 a) i.
Proof. intros Keep Watched. unfold ld64. now rewrite (Keep _ Watched). Qed.
Lemma row_transfer m t p : Frame m t ->
  AguaLPendingNameFields.Row t p -> AguaLPendingNameFields.Row m p.
Proof.
  intros Keep (a & h & stamp & A & Stamp & Live & Ptr).
  rewrite (load _ _ a _ Keep (or_intror A)) in Stamp.
  rewrite (load _ _ a _ Keep (or_intror A)) in Ptr.
  exists a,h,stamp. exact (conj A (conj Stamp (conj Live Ptr))).
Qed.
Lemma back m t q : Frame m t -> Rule t q -> Rule m q.
Proof.
  intros Keep (p & rules & count & j & [Ptr Tag] & Base & Count & Bound & At).
  rewrite (load _ _ 136 _ Keep (or_introl eq_refl)) in Tag.
  rewrite (load _ _ 136 _ Keep (or_introl eq_refl)) in Base.
  rewrite (load _ _ 136 _ Keep (or_introl eq_refl)) in Count.
  exists p,rules,count,j. split;[|exact (conj Base (conj Count (conj Bound At)))].
  exact (conj (row_transfer _ _ _ Keep Ptr) Tag).
Qed.
Theorem transfer m t : Frame m t -> Table m -> Table t.
Proof.
  intros Keep All q base count (mode & Pointer & Mode & Live & Base & Count & Many)
    j n Inside Read.
  rewrite (load _ _ 136 _ Keep (or_introl eq_refl)) in Mode.
  rewrite (load _ _ 136 _ Keep (or_introl eq_refl)) in Base.
  rewrite (load _ _ 136 _ Keep (or_introl eq_refl)) in Count.
  rewrite (load _ _ 136 _ Keep (or_introl eq_refl)) in Read.
  refine (All q base count _ j n Inside Read).
  exists mode. exact (conj (back _ _ _ Keep Pointer)
    (conj Mode (conj Live (conj Base (conj Count Many))))).
Qed.
End AguaLPendingRuleStartVisit.
