(** The successful source installer appends exactly the unpinned definition
    and opaque bodies and every theorem, in declaration order. A suspension
    sees the actual source environment just before its declaration. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat Sorting.Sorted micromega.Lia.
From ConLeche Require Import Syntax BlockInstall CoreNative SourceIndex SourcePins SourceTrustStage
  SourceCheckerSplit CachedState CachedDeclarationChecks CachedPending CachedInstallDriver
  AguaLPendingRichQueue.
Import ListNotations.
Open Scope nat_scope.
Unset Implicit Arguments.
Module AguaLPendingSourceOrder.
Import BlockInstallation CachedState CachedInstallDriver.
Local Opaque Name_mem.

Definition eligible d : bool :=
  match d with
  | DeclDefn cv _ _ =>
      if Name_mem (cv_name cv) CoreNative.CoreNative.natOpNames ||
         Name_mem (cv_name cv) CoreNative.CoreNative.natDivModNames then false else true
  | DeclThm _ _ => true
  | DeclOpaque cv _ =>
      if Name_mem (cv_name cv) SourceTrustStage.SourceTrustStage.reduceOpNames then false else true
  | _ => false
  end.

Fixpoint indices (i : nat) (ds : list Declaration) : list nat :=
  match ds with
  | [] => []
  | d :: tail =>
      if eligible d then i :: indices (S i) tail else indices (S i) tail
  end.

Lemma indices_lower i ds j : In j (indices i ds) -> i <= j.
Proof.
  revert i. induction ds as [|d tail IH]; intros i InList.
  - inversion InList.
  - cbn [indices] in InList. destruct (eligible d).
    + destruct InList as [Same|Later]; [lia|].
      pose proof (IH (S i) Later). lia.
    + pose proof (IH (S i) InList). lia.
Qed.

Lemma increasing i ds : StronglySorted lt (indices i ds).
Proof.
  revert i. induction ds as [|d tail IH]; intro i.
  - constructor.
  - cbn [indices]. destruct (eligible d); [|exact (IH (S i))].
    constructor; [exact (IH (S i))|].
    apply Forall_forall. intros j Later. exact (indices_lower (S i) tail j Later).
Qed.

Lemma indices_spec start ds k :
  In (start + k) (indices start ds) <->
  exists d, nth_error ds k = Some d /\ eligible d = true.
Proof.
  revert start k. induction ds as [|d tail IH]; intros start k.
  - split; [intro Empty; inversion Empty|].
    intros [x [At _]]. destruct k; discriminate.
  - cbn [indices]. destruct k as [|k].
    + rewrite Nat.add_0_r. cbn [nth_error]. split.
      * destruct (eligible d) eqn:Active.
        -- intro. exists d. exact (conj eq_refl Active).
        -- intro Later. pose proof (indices_lower (S start) tail start Later). lia.
      * intros [x [At Active]]. injection At as Same. subst x. rewrite Active. left. reflexivity.
    + replace (start + S k) with (S start + k) by lia.
      cbn [nth_error]. rewrite <- (IH (S start) k).
      destruct (eligible d); [|reflexivity].
      split; [intros [Here|Later]; [lia|exact Later]|intro Later; right; exact Later].
Qed.

Corollary indices_zero ds k :
  In k (indices 0 ds) <-> exists d, nth_error ds k = Some d /\ eligible d = true.
Proof. exact (indices_spec 0 ds k). Qed.

Definition added i fe d :=
  if eligible d then
    match AguaLPendingRichQueue.from_declaration d with
    | Some g => [CachedPending.mkPending g i (SourceIndex.visibleBelow fe)]
    | None => []
    end
  else [].

Lemma added_positions i fe d :
  map CachedPending.position (added i fe d) = if eligible d then [i] else [].
Proof.
  destruct d as [cv|cv v hint|cv v|cv v|kind|block np|kind cv];
    cbn [added eligible AguaLPendingRichQueue.from_declaration]; try reflexivity.
  - destruct (Name_mem (cv_name cv) CoreNative.CoreNative.natOpNames ||
              Name_mem (cv_name cv) CoreNative.CoreNative.natDivModNames); reflexivity.
  - destruct (Name_mem (cv_name cv) SourceTrustStage.SourceTrustStage.reduceOpNames); reflexivity.
Qed.

Lemma added_entry i fe d entry :
  In entry (added i fe d) ->
  eligible d = true /\ AguaLPendingRichQueue.from_declaration d = Some (CachedPending.group entry) /\
  CachedPending.position entry = i /\ CachedPending.visibility entry = SourceIndex.visibleBelow fe.
Proof.
  unfold added. destruct (eligible d); [|intro Empty; inversion Empty].
  destruct (AguaLPendingRichQueue.from_declaration d) as [g|]; [|intro Empty; inversion Empty].
  intros [Same|Empty]; [subst entry|inversion Empty]. repeat split; reflexivity.
Qed.

Lemma step_added immediate i fe pend d next ps post :
  step immediate i fe pend d empty = ret ((next,ps),post) ->
  ps = pend ++ added i fe d.
Proof.
  intro Run.
  assert (Keep : forall decl, keep immediate fe pend decl empty = ret ((next,ps),post) ->
                               ps = pend ++ []).
  { intros decl Kept. unfold keep in Kept.
    apply CachedDeclarationChecks.bind_run in Kept as [after [st [_ Result]]].
    rewrite app_nil_r. inversion Result. reflexivity. }
  destruct d as [cv|cv v hint|cv v|cv v|kind|block np|kind cv];
    cbn [step] in Run; cbn [added eligible AguaLPendingRichQueue.from_declaration].
  - exact (Keep _ Run).
  - destruct (Name_mem (cv_name cv) CoreNative.CoreNative.natOpNames ||
              Name_mem (cv_name cv) CoreNative.CoreNative.natDivModNames).
    + exact (Keep _ Run).
    + apply CachedDeclarationChecks.bind_run in Run as [u [st [_ Result]]].
      inversion Result. reflexivity.
  - apply CachedDeclarationChecks.bind_run in Run as [u [st [_ Body]]].
    apply CachedDeclarationChecks.bind_run in Body as [v' [st' [_ Result]]].
    inversion Result. reflexivity.
  - destruct (Name_mem (cv_name cv) SourceTrustStage.SourceTrustStage.reduceOpNames).
    + exact (Keep _ Run).
    + apply CachedDeclarationChecks.bind_run in Run as [u [st [_ Result]]].
      inversion Result. reflexivity.
  - exact (Keep _ Run).
  - exact (Keep _ Run).
  - exact (Keep _ Run).
Qed.

Lemma decl_added immediate p d next :
  declStep immediate p d = inr next ->
  pendingChecks next = pendingChecks p ++ added (position p) (environment p) d.
Proof.
  unfold declStep. destruct (SourcePins.andPinOk d); [|discriminate].
  destruct (step immediate (position p) (environment p) (pendingChecks p) d empty)
    as [err|[[fe ps] post]] eqn:Run; [discriminate|].
  intro Result. injection Result as Same. subst next.
  exact (step_added immediate _ _ _ _ _ _ _ Run).
Qed.

Lemma positions_from immediate ds start p :
  install immediate ds start = inr p ->
  map CachedPending.position (pendingChecks p) =
    map CachedPending.position (pendingChecks start) ++ indices (position start) ds.
Proof.
  revert start. induction ds as [|d tail IH]; intros start Run.
  - cbn [install] in Run. injection Run as Same. subst p. cbn [indices]. rewrite app_nil_r. reflexivity.
  - cbn [install] in Run.
    destruct (declStep immediate start d) as [err|next] eqn:Step; [discriminate|].
    rewrite (IH next Run), (decl_added _ _ _ _ Step), (step_position _ _ _ _ Step).
    rewrite map_app, added_positions, <- app_assoc.
    cbn [indices]. destruct (eligible d); reflexivity.
Qed.

Theorem positions immediate ds p :
  install immediate ds initial = inr p ->
  map CachedPending.position (pendingChecks p) = indices 0 ds.
Proof. intro Run. exact (positions_from immediate ds initial p Run). Qed.

Lemma member_from immediate ds start p entry :
  install immediate ds start = inr p -> In entry (pendingChecks p) ->
  In entry (pendingChecks start) \/
  exists i d pre, nth_error ds i = Some d /\ eligible d = true /\
    AguaLPendingRichQueue.from_declaration d = Some (CachedPending.group entry) /\
    CachedPending.position entry = position start + i /\
    install immediate (firstn i ds) start = inr pre /\
    CachedPending.visibility entry = SourceIndex.visibleBelow (environment pre).
Proof.
  revert start. induction ds as [|d tail IH]; intros start Run InList.
  - cbn [install] in Run. injection Run as Same. subst p. left. exact InList.
  - cbn [install] in Run.
    destruct (declStep immediate start d) as [err|next] eqn:Step; [discriminate|].
    destruct (IH next Run InList) as [Before|(i & x & pre & At & Active & Group & Pos & Prefix & Vis)].
    + rewrite (decl_added _ _ _ _ Step) in Before. apply in_app_or in Before.
      destruct Before as [Old|New]; [left; exact Old|].
      destruct (added_entry _ _ _ _ New) as (Active & Group & Pos & Vis).
      right. exists 0, d, start. split; [reflexivity|]. split; [exact Active|].
      split; [exact Group|]. split; [rewrite Nat.add_0_r; exact Pos|].
      split; [reflexivity|exact Vis].
    + right. exists (S i), x, pre. split; [exact At|]. split; [exact Active|].
      split; [exact Group|]. split.
      * rewrite (step_position _ _ _ _ Step) in Pos. lia.
      * split; [|exact Vis]. cbn [firstn install]. rewrite Step. exact Prefix.
Qed.

Theorem member immediate ds p entry :
  install immediate ds initial = inr p -> In entry (pendingChecks p) ->
  exists d pre, nth_error ds (CachedPending.position entry) = Some d /\ eligible d = true /\
    AguaLPendingRichQueue.from_declaration d = Some (CachedPending.group entry) /\
    install immediate (firstn (CachedPending.position entry) ds) initial = inr pre /\
    CachedPending.visibility entry = SourceIndex.visibleBelow (environment pre).
Proof.
  intros Run InList.
  destruct (member_from immediate ds initial p entry Run InList)
    as [Empty|(i & d & pre & At & Active & Group & Pos & Prefix & Vis)].
  - inversion Empty.
  - change (CachedPending.position entry = i) in Pos. rewrite Pos.
    exists d, pre. exact (conj At (conj Active (conj Group (conj Prefix Vis)))).
Qed.

Theorem occurrence immediate ds p i d :
  install immediate ds initial = inr p -> nth_error ds i = Some d -> eligible d = true ->
  exists entry pre, In entry (pendingChecks p) /\ CachedPending.position entry = i /\
    AguaLPendingRichQueue.from_declaration d = Some (CachedPending.group entry) /\
    install immediate (firstn i ds) initial = inr pre /\
    CachedPending.visibility entry = SourceIndex.visibleBelow (environment pre).
Proof.
  intros Run At Active.
  assert (Found : In i (map CachedPending.position (pendingChecks p))).
  { rewrite (positions _ _ _ Run). apply (proj2 (indices_zero ds i)).
    exists d. exact (conj At Active). }
  apply in_map_iff in Found as [entry [Pos Inside]].
  destruct (member _ _ _ _ Run Inside) as (x & pre & Read & _ & Group & Prefix & Vis).
  rewrite Pos in Read, Prefix. rewrite At in Read. injection Read as Same. subst x.
  exists entry, pre. exact (conj Inside (conj Pos (conj Group (conj Prefix Vis)))).
Qed.

End AguaLPendingSourceOrder.
Print Assumptions
  AguaLPendingSourceOrder.positions
  AguaLPendingSourceOrder.increasing
  AguaLPendingSourceOrder.indices_zero
  AguaLPendingSourceOrder.member
  AguaLPendingSourceOrder.occurrence.
