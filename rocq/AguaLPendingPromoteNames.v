(** A temporary clear of CTL[1] hides the scratch rows. Record actual
    extension of both tables, so restoring the flag can also recover
    every old scratch view. This argument only needs the name stores. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLHoistFrame AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLFrontIdGet
  AguaLArenaNameGraph AguaLArenaNamePhysical AguaLArenaNameStores AguaLArenaNameGraphExtension
  AguaLArenaNameGraphAppend AguaLArenaNumberFreshDenotation AguaLArenaNumberCallStores
  AguaLArenaAnonCallStores AguaLArenaAnonCallObservation AguaLArenaReadFrameStores
  AguaLArenaNamePoolBytes AguaLArenaStringFreshDenotation AguaLArenaStringCallStores
  AguaLArenaExtraConstructorFrame AguaLArenaExtraProtectedMemory AguaLExtraProtectedWrites
  AguaLArenaStoreReflag AguaLArenaNameReflag AguaLArenaHandle
  AguaLPendingLqPath AguaLPendingPinPushes AguaLPendingGraphPath
  AguaLPendingGraphCanon AguaLPendingPinEffects AguaLPendingRomProbes
  AguaCheckerNullaryPush AguaCheckerNumberPush AguaCheckerStringPush AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLHoistFrame AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLFrontIdGet
  AguaLArenaNameGraph AguaLArenaNamePhysical AguaLArenaNameStores AguaLArenaNameGraphExtension
  AguaLArenaNameGraphAppend AguaLArenaNumberFreshDenotation AguaLArenaNumberCallStores
  AguaLArenaAnonCallStores AguaLArenaAnonCallObservation AguaLArenaReadFrameStores
  AguaLArenaNamePoolBytes AguaLArenaStringFreshDenotation AguaLArenaStringCallStores
  AguaLArenaExtraConstructorFrame AguaLArenaExtraProtectedMemory AguaLExtraProtectedWrites
  AguaLArenaStoreReflag AguaLArenaNameReflag AguaLArenaHandle
  AguaLPendingLqPath AguaLPendingPinPushes AguaLPendingGraphPath.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingPromoteNames.
Local Notation P := AguaCheckerSourceProgram.
Module E := AguaLPendingPinEffects.

Inductive nameOperation := Anonymous | Numeric | Text.
Definition nameTag c := match c with Anonymous => CAnon | Numeric => CNum | Text => CStr end.
Definition main c := match c with
  | Anonymous => "intern_nanon" | Numeric => "intern_nnum" | Text => "intern_nstr"
  end.
Definition helpers c := match c with
  | Anonymous => ["nanon_find"]
  | Numeric => ["nnum_find"]
  | Text => ["nstr_find";"nstr_match";"lit_hash";"limbs_eq"]
  end.
Definition here c f := existsb (String.eqb f) (main c :: helpers c).
Definition allowed c f := here c f || String.eqb f (procedure (nameTag c)).
Definition spec c := Domain (here c)
  (fun f es => String.eqb f (procedure (nameTag c)) && E.persistent es) E.scratch.
Lemma checked c : check (spec c) P = true.
Proof. destruct c; vm_compute; reflexivity. Qed.

(** The only writes anywhere in these three closures are the designated
    push. This second check supplies the arrays and control cells for the
    other graphs after restoring the saved flag. *)
Definition confined c (p:program) :=
  let schema := constructorSchema (nameTag c) in
  forallb (fun entry => negb (allowed c (fst entry)) ||
    extraStoreWrites (recordArray schema) (slotArray schema)
      (column (nameTag c)) (countAddress schema) (allowed c) (body (snd entry))) p.
Lemma confined_all c : confined c P = true.
Proof. destruct c; vm_compute; reflexivity. Qed.
Lemma confines c p : confined c p = true ->
  ExtraStoreProgram (recordArray (constructorSchema (nameTag c)))
    (slotArray (constructorSchema (nameTag c))) (column (nameTag c))
    (countAddress (constructorSchema (nameTag c))) (allowed c) p.
Proof.
  induction p as [|[key decl] tail IH]; intros All f fd Good Find; [discriminate|].
  cbn [confined forallb fst snd] in All. apply andb_true_iff in All as [One Rest].
  cbn [lookup] in Find. destruct (String.eqb f key) eqn:Same.
  - apply String.eqb_eq in Same. subst f. injection Find as Equal. subst fd.
    rewrite Good in One. exact One.
  - exact (IH Rest _ _ Good Find).
Qed.
Local Opaque AguaCheckerSourceProgram exec invoke U W add set64.

Lemma frame c k args s values t :
  invoke P (exec P k) (main c) args s = Ok (values,t) ->
  Footprint (nameTag c) (heap s) (heap t).
Proof.
  intro Run. assert (Permit : allowed c (main c) = true) by (destruct c; reflexivity).
  destruct (@call_extra_store_frame _ _ (column (nameTag c)) _ _ P k _ _ _ _ _
    (records_ctl_distinct _ (constructor_schema_wf (nameTag c)))
    (slots_ctl_distinct _ (constructor_schema_wf (nameTag c)))
    ltac:(destruct c; discriminate) (confines _ _ (confined_all c)) Permit Run)
    as [Arrays Control _ _ Sizes].
  constructor.
  - intros a X R S Other. exact (Arrays a R S X Other).
  - exact Control.
  - exact (Sizes _).
Qed.

Definition During before m := exists graph,
  NameStores graph m /\ nameScratchOpen graph = false /\ NameGraphExtend before graph.

Lemma chain a b c : NameGraphExtend a b -> NameGraphExtend b c -> NameGraphExtend a c.
Proof.
  intros [B [[AP SP NP] [AS SS NS]]] [C [[BP TP MP] [BS TS MS]]].
  split; [exact (eq_trans C B)|]. split; constructor; intros i x Old.
  - exact (BP _ _ (AP _ _ Old)).
  - exact (TP _ _ (SP _ _ Old)).
  - exact (MP _ _ (NP _ _ Old)).
  - exact (BS _ _ (AS _ _ Old)).
  - exact (TS _ _ (SS _ _ Old)).
  - exact (MS _ _ (NS _ _ Old)).
Qed.

Lemma unchanged g m t : HoistFrame m t -> During g m -> During g t.
Proof.
  intros F (h & Seen & Mode & Ext). exists h. split; [|exact (conj Mode Ext)].
  exact (name_stores_read_frame h m t
    (AguaLHoistFrame.store CAnon _ _ F) (AguaLHoistFrame.store CStr _ _ F)
    (AguaLHoistFrame.store CNum _ _ F)
    (hoist_frame_arrays _ _ F (Tiered 0 false) ltac:(cbn [arr]; lia) ltac:(discriminate))
    (hoist_frame_arrays _ _ F (Tiered 0 true) ltac:(cbn [arr]; lia) ltac:(discriminate))
    Seen).
Qed.
Lemma blocked g s test : During g (heap s) ->
  evalC test s = Ok true -> E.scratch test = true -> False.
Proof.
  intros (h & Stores & Off & _) Test Kind. rewrite (E.test_shape _ Kind) in Test.
  cbn [evalC evalE bind] in Test.
  destruct (ld64 (heap s) (tier0 1) (W 1)) as [v|err] eqn:Read;
    cbn [bind evalCmp] in Test; [|discriminate].
  pose proof (proj1 (proj1 Stores)) as Flag.
  rewrite (front_id_ld64 _ _ _ _ Read),Off in Flag. rewrite Flag in Test. discriminate.
Qed.

Lemma appended g h u m :
  NameGraphExtend g h -> nameScratchOpen h = false ->
  NameGraphExtend h u -> NameStores u m -> During g m.
Proof.
  intros Old Mode New Stores. exists u.
  exact (conj Stores (conj (eq_trans (proj1 New) Mode) (chain _ _ _ Old New))).
Qed.

Theorem inserts c root fuel actual initial g :
  Leaves (spec c) (During g) root fuel actual initial.
Proof.
  intros owner k outputs f args s vs replies t Allowed Path Eval Run (h & Stores & Mode & Ext).
  change (String.eqb f (procedure (nameTag c)) && E.persistent args = true) in Allowed.
  apply andb_true_iff in Allowed as [Kind Tier]. apply String.eqb_eq in Kind. subst f.
  destruct (E.first_argument _ _ _ Tier Eval) as [tail Values]. subst vs.
  destruct c.
  - destruct (proj1 (AguaLPendingGraphCanon.guarded _ _ _ _ _ _ _ _ Path) _ Eval eq_refl tail eq_refl)
      as (j & d & Same & Probe). subst tail.
    destruct (anon_call_stores_persistent h P "nanon_push" k checker_nanon_push_growth
      s j d replies t (W 0) Stores Mode Probe checker_nanon_push_lookup Run)
      as (_ & _ & _ & After & _).
    eapply appended; [exact Ext|exact Mode| |exact After].
    unfold anonAfter. apply append_name_graph_extend.
  - destruct (proj2 (AguaLPendingGraphCanon.guarded _ _ _ _ _ _ _ _ Path) _ Eval eq_refl tail eq_refl)
      as (pre & num & j & d & Same & Probe). subst tail.
    destruct (number_call_stores_persistent h P "nnum_push" k s pre num j d
      replies t (W 0) Stores Mode Probe checker_nnum_push_lookup Run) as (_ & _ & After & _).
    eapply appended; [exact Ext|exact Mode| |exact After].
    unfold numberAfter. apply append_name_graph_extend.
  - destruct (AguaLPendingRomProbes.miss_string _ _ _ _ _ _ _ _ _ _ Path Eval)
      as (pre & o & l & hash & j & d & Same & Hash & Probe). subst tail.
    destruct (string_call_stores_persistent h P "nstr_push" k s pre o l hash j d replies t (W 0)
      Stores Mode Hash Probe checker_nstr_push_lookup Run) as (_ & _ & After & _).
    eapply appended; [exact Ext|exact Mode| |exact After].
    unfold stringAfter. apply append_name_graph_extend.
Qed.

Theorem during c k args s values t g :
  NameStores g (heap s) -> nameScratchOpen g = false ->
  invoke P (exec P k) (main c) args s = Ok (values,t) ->
  During g (heap t).
Proof.
  intros Seen Closed Run.
  assert (Start : During g (heap s)).
  { exists g. exact (conj Seen (conj Closed (conj eq_refl
      (conj (name_rows_extend_refl _) (name_rows_extend_refl _))))). }
  exact (AguaLPendingGraphPath.call (spec c) (During g) (main c) k args (heap s)
    (checked c) (unchanged g) (blocked g) (inserts c (main c) k args (heap s) g)
    s values t ltac:(destruct c; reflexivity) eq_refl Start Run).
Qed.

End AguaLPendingPromoteNames.
