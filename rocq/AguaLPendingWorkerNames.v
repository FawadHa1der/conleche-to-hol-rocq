(** Neither tier of the three name tables changes in a worker. Only
    bytes from *live* old string records matter; the scratch tier is
    empty after scratch_enter. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLBcePostContract AguaLBcePost
  AguaLProtectedArray AguaLProtectedControlCell AguaLArenaMemory AguaLArenaHandle
  AguaLArenaSchema AguaLArenaSchemas AguaLArenaSchemaArrays AguaLArenaTable
  AguaLArenaRelation AguaLArenaStoreReadFrame AguaLArenaReadFrameStores
  AguaLArenaNameGraph AguaLArenaNamePhysical AguaLArenaNameStores
  AguaLArenaNameStoreObservation AguaLArenaNameStringRecord AguaLArenaNameStringRelation
  AguaLArenaNameNumberRelation AguaLArenaPoolReadback AguaLPendingGraphReset
  AguaLPendingPersistentCode AguaLPendingPersistentFrame AguaLPendingPersistentSyntax
  AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLBcePostContract AguaLBcePost
  AguaLProtectedArray AguaLProtectedControlCell AguaLArenaMemory AguaLArenaHandle
  AguaLArenaSchema AguaLArenaSchemas AguaLArenaSchemaArrays AguaLArenaTable
  AguaLArenaRelation AguaLArenaStoreReadFrame AguaLArenaReadFrameStores
  AguaLArenaNameGraph AguaLArenaNamePhysical AguaLArenaNameStores
  AguaLArenaNameStoreObservation AguaLArenaNameStringRecord AguaLArenaNameStringRelation
  AguaLArenaNameNumberRelation AguaLArenaPoolReadback AguaLPendingGraphReset
  AguaLPendingPersistentCode AguaLPendingPersistentFrame AguaLPendingPersistentSyntax.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingWorkerNames.
Local Notation P := AguaCheckerSourceProgram.
Definition tables := [CAnon; CStr; CNum].
Definition safe c b :=
  let a := constructorSchema c in
  arraySafeb (recordArray a) active b && arraySafeb (slotArray a) active b &&
  controlSafeb (add (countAddress a) (W 1)) active b.
Definition check (p : program) := forallb
  (fun e => negb (active (fst e)) || forallb (fun c => safe c (body (snd e))) tables) p.
Lemma checked : check P = true.
Proof. vm_compute; reflexivity. Qed.
Lemma closed p : check p = true ->
  forall f fd, active f = true -> lookup p f = Some fd ->
  forall c, In c tables -> safe c (body fd) = true.
Proof.
  induction p as [|[key decl] rest IH]; intros Program f fd Good Find; [discriminate|].
  cbn [check forallb fst snd] in Program. apply andb_true_iff in Program as [Head Tail].
  cbn [lookup] in Find. destruct (String.eqb f key) eqn:Same.
  - apply String.eqb_eq in Same. subst f. injection Find as E. subst fd.
    rewrite Good in Head. cbn [negb orb] in Head. exact (proj1 (forallb_forall (fun c => safe c (body decl)) tables) Head).
  - exact (IH Tail _ _ Good Find).
Qed.
Local Opaque AguaCheckerSourceProgram.
Lemma frame k v g s vs t c :
  In c tables -> Frame (heap s) (heap t) ->
  invoke P (exec P k) "check_value_group" [v;g] s = Ok (vs,t) ->
  StoreReadFrame (constructorSchema c) (heap s) (heap t).
Proof.
  intros Member [Ctl Arrays] Run.
  assert (Facts : forall f fd, active f = true -> lookup P f = Some fd ->
      (arraySafeb (recordArray (constructorSchema c)) active (body fd) = true /\
       arraySafeb (slotArray (constructorSchema c)) active (body fd) = true) /\
      controlSafeb (add (countAddress (constructorSchema c)) (W 1)) active (body fd) = true).
  { intros f fd Good Find. pose proof (closed _ checked _ _ Good Find _ Member) as A.
    unfold safe in A. now rewrite !andb_true_iff in A. }
  constructor.
  - exact (proj2 (proj2 (@invoke_sizes P (exec P k) _ _ _ _ _ (@fsound_exec P k) Run)) _).
  - exact (Ctl (W 62) eq_refl).
  - exact (Ctl (W 1) eq_refl).
  - intros u Small. destruct (tier_small_cases _ Small) as [ -> | -> ].
    + unfold count. rewrite !add_zero. apply Ctl. destruct c; reflexivity.
    + exact (call_control_preserved (add (countAddress (constructorSchema c)) (W 1))
        active P k "check_value_group" _ _ _ _ (fun f fd A L => proj2 (Facts f fd A L)) eq_refl Run).
  - intro u. split.
    + exact (call_array_preserved (recordArray (constructorSchema c)) active P k "check_value_group"
        _ _ _ _ (fun f fd A L => proj1 (proj1 (Facts f fd A L))) eq_refl Run
        (tierA (recordArray (constructorSchema c)) u) eq_refl).
    + exact (call_array_preserved (slotArray (constructorSchema c)) active P k "check_value_group"
        _ _ _ _ (fun f fd A L => proj2 (proj1 (Facts f fd A L))) eq_refl Run
        (tierA (slotArray (constructorSchema c)) u) eq_refl).
Qed.

(** Restrict the record-preservation obligation in read_framed_store
    to actual rows. No requirement on unallocated pool contents. *)
Lemma live_tier A D kind schema eq R hash KP m mf t tb : U t<2 -> StoreReadFrame schema m mf ->
  (forall i a,U i < U (count schema m t) -> R m t i a -> R mf t i a) ->
  (forall i,hash mf t i=hash m t i) -> (forall i key,KP m t i key -> KP mf t i key) ->
  TierRelation A D kind schema eq R hash KP m t tb -> TierRelation A D kind schema eq R hash KP mf t tb.
Proof.
  intros Tier Obs RecordsPost Hash KeysPost [Count [Cap [Room [Records [Forward [Back [Bounds [Keys Reach]]]]]]]].
  unfold TierRelation; rewrite (read_frame_count schema m mf Obs t Tier),(proj1 (read_frame_arrays schema m mf Obs t)).
  split; [exact Count|split; [exact Cap|split; [exact Room|split]]].
  - intros i a At. apply RecordsPost; [|exact (Records _ _ At)].
    rewrite Count. assert (Small : (Z.to_nat (U i) < List.length (nodes tb))%nat)
      by (apply nth_error_Some; rewrite At; discriminate). pose proof (U_range i). lia.
  - split; [exact Forward|split; [exact Back|]].
    unfold SlotsOK; rewrite (read_framed_slot_count schema m mf t Obs); split.
    + intros j J; rewrite (proj1 (read_framed_slot schema m mf t j Obs)); exact (Bounds j J).
    + split.
      * intros j J Live; rewrite (proj1 (read_framed_slot schema m mf t j Obs)) in Live|-*.
        rewrite (proj2 (read_framed_slot schema m mf t j Obs)); apply KeysPost,Keys; assumption.
      * intros i I; rewrite Hash; destruct (Reach i I) as [d [At Path]]; exists d; split.
        -- rewrite (proj1 (read_framed_slot schema m mf t _ Obs)); exact At.
        -- intros e E; rewrite (proj1 (read_framed_slot schema m mf t _ Obs)); exact (Path e E).
Qed.
Lemma live_store A D kind schema eq R hash KP m mf on persistent scratch :
  StoreReadFrame schema m mf ->
  (forall t i a,U t < 2 -> U i < U (count schema m t) -> R m t i a -> R mf t i a) ->
  (forall t i,hash mf t i=hash m t i) -> (forall t i key,KP m t i key -> KP mf t i key) ->
  StoreRelation A D kind schema eq R hash KP m on persistent scratch ->
  StoreRelation A D kind schema eq R hash KP mf on persistent scratch.
Proof.
  intros Obs Records Hash Keys [[Room Base] [Open [Persistent [Scratch [Low High]]]]].
  unfold StoreRelation; rewrite (read_frame_control_size _ _ _ Obs),
    (read_frame_generation _ _ _ Obs),(read_frame_open _ _ _ Obs).
  split; [exact (conj Room Base)|split; [exact Open|split]].
  - exact (live_tier A D kind schema eq R hash KP m mf (W 0) persistent eq_refl Obs
      (fun i a => Records (W 0) i a eq_refl) (Hash _) (Keys _) Persistent).
  - split.
    + exact (live_tier A D kind schema eq R hash KP m mf (W 1) scratch eq_refl Obs
        (fun i a => Records (W 1) i a eq_refl) (Hash _) (Keys _) Scratch).
    + split; exact (read_framed_layout schema m mf _ Obs Low) || exact (read_framed_layout schema m mf _ Obs High).
Qed.

Theorem transfer graph m mf :
  (forall c, In c tables -> StoreReadFrame (constructorSchema c) m mf) ->
  Slices m mf CStr 1 2 ->
  NameStores (resetNames graph true) m -> NameStores (resetNames graph true) mf.
Proof.
  intros Frames Str [Obs [Anon [Strings Numbers]]].
  pose proof (Frames CStr (or_intror (or_introl eq_refl))) as S.
  pose proof (Frames CNum (or_intror (or_intror (or_introl eq_refl)))) as N.
  apply name_stores_join.
  - eapply read_framed_nullary_store; [exact (Frames CAnon (or_introl eq_refl))|exact Anon].
  - eapply live_store; [exact S| | | |exact Strings].
    + intros t i key Small Live. destruct (tier_small_cases _ Small) as [ -> | -> ].
      * unfold NameStringConsRecord,NameStringRecord.
        rewrite !(read_framed_field (constructorSchema CStr) m mf (W 0) i _ S),
          !name_pool_bytes_words,(Str i Live). trivial.
      * pose proof (str_count _ _ _ (proj2 (proj2 Obs))) as Empty.
        change (U (count (constructorSchema CStr) m (W 1)) = 0) in Empty.
        pose proof (U_range i). lia.
    + intros t i. unfold nameStringStoredHash. rewrite (read_framed_field _ _ _ _ _ _ S). reflexivity.
    + intros t i key. unfold nameStringStoredHash. rewrite (read_framed_field _ _ _ _ _ _ S). trivial.
  - eapply read_framed_store; [exact N| | | |exact Numbers].
    + intros t i key. unfold NameNumberRecord. rewrite !(read_framed_field _ _ _ _ _ _ N). trivial.
    + intros t i. unfold nameNumberHash. rewrite !(read_framed_field _ _ _ _ _ _ N). reflexivity.
    + intros t i key. unfold nameNumberHash. rewrite !(read_framed_field _ _ _ _ _ _ N). trivial.
Qed.
Theorem worker graph k v g s vs t :
  Frame (heap s) (heap t) -> Slices (heap s) (heap t) CStr 1 2 ->
  NameStores (resetNames graph true) (heap s) ->
  invoke P (exec P k) "check_value_group" [v;g] s = Ok (vs,t) ->
  NameStores (resetNames graph true) (heap t).
Proof.
  intros F Pool Before Run. exact (transfer _ _ _ (fun c C => frame _ _ _ _ _ _ c C F Run) Pool Before).
Qed.
End AguaLPendingWorkerNames.
Print Assumptions AguaLPendingWorkerNames.frame AguaLPendingWorkerNames.transfer
  AguaLPendingWorkerNames.worker.
