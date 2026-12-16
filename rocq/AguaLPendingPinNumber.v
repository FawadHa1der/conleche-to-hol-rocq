(** A reached persistent numeric-name push uses the slot returned by the
    two-field FNV probe in intern_nnum.  Physical stores and old name views
    extend even when no denotation of the parent handle has yet been proved. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaProbe AguaLArenaStoreProbe
  AguaLArenaGrowHash AguaLArenaPackedInternCode AguaLArenaPackedInternControl
  AguaLArenaNumberInternCode AguaLArenaNumberFindReady AguaLArenaNameNumberRelation
  AguaLArenaNameGraph AguaLArenaNamePhysical AguaLArenaNameStores AguaLArenaNameGraphExtension
  AguaLArenaNameGraphAppend AguaLArenaNumberFreshDenotation AguaLArenaNumberCallStores
  AguaLArenaNameLevelInvariant AguaLArenaLevelStores AguaLArenaLevelPhysical
  AguaLPendingPinLiteral AguaLPendingGraphState AguaLPendingPinTargets
  AguaLPendingPinAnon AguaLPendingPinGuarded
  AguaCheckerNumberFind AguaCheckerNumberPush AguaCheckerNumberIntern AguaCheckerSourceProgram.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaProbe AguaLArenaStoreProbe
  AguaLArenaGrowHash AguaLArenaPackedInternCode AguaLArenaPackedInternControl
  AguaLArenaNumberInternCode AguaLArenaNumberFindReady AguaLArenaNameNumberRelation
  AguaLArenaNameGraph AguaLArenaNamePhysical AguaLArenaNameStores AguaLArenaNameGraphExtension
  AguaLArenaNameGraphAppend AguaLArenaNumberFreshDenotation AguaLArenaNumberCallStores
  AguaLArenaNameLevelInvariant AguaLArenaLevelStores AguaLArenaLevelPhysical
  AguaLPendingPinLiteral AguaLPendingGraphState AguaLPendingPinTargets.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingPinNumber.
Local Notation P := AguaCheckerSourceProgram.

Definition Miss m pre num j d :=
  nameNumberProbe m (W 0) pre num = [W 0;W 0;j;d].
Definition Guard (f:string) m (xs:list word) :=
  f = "nnum_push" -> forall tail, xs = W 0 :: tail ->
    exists pre num j d, tail = [pre;num;j] /\ Miss m pre num j d.
Lemma other f m xs : String.eqb f "nnum_push" = false -> Guard f m xs.
Proof.
  intros Different Same. subst f. rewrite String.eqb_refl in Different. discriminate Different.
Qed.
Local Notation Safe := (AguaLPendingPinGuarded.Scope Guard "nnum_push").
Local Notation usual := (AguaLPendingPinGuarded.usual Guard "nnum_push" other).
Lemma verified : AguaLPendingPinGuarded.checkAll "nnum_push" "intern_nnum" P = true.
Proof. vm_compute. reflexivity. Qed.

Local Opaque AguaCheckerSourceProgram invoke exec W U add.

(** The scratch arm cannot fall through to the persistent push. Its own
    call to nnum_push necessarily carries the nonzero tier word. *)
Lemma scratch_stop k sb s t :
  step P (exec P k) (packedScratch "nnum_find" "nnum_push" sb) s <> Ok (Normal,t).
Proof.
  intro Run.
  destruct (AguaLPendingPinAnon.normal_tail _ _ _ _ _ Run) as [a A].
  destruct (AguaLPendingPinAnon.normal_tail _ _ _ _ _ A) as [b B].
  destruct (AguaLPendingPinAnon.normal_tail _ _ _ _ _ B) as [c C].
  rewrite packed_return in C. discriminate C.
Qed.

Lemma scratch k sb s : Safe k (packedScratch "nnum_find" "nnum_push" sb) s.
Proof.
  split; [apply usual;reflexivity|].
  intros a _. split; [apply usual;reflexivity|].
  intros b _. split; [|intros;exact I].
  intros vs Args _ tail Equal. subst vs.
  cbn [evalArgs evalE bind] in Args.
  pose proof (f_equal (fun r => match r with Ok l => hd (W 0) l | Error _ => W 0 end)
    Args) as Bad.
  exact (False_rect _ (AguaLPendingPinAnon.one_ne_zero Bad)).
Qed.

Lemma cold k sb s :
  Safe k (Ite packedOpen (packedScratch "nnum_find" "nnum_push" sb) Skip) s /\
  forall t, step P (exec P k)
    (Ite packedOpen (packedScratch "nnum_find" "nnum_push" sb) Skip) s = Ok (Normal,t) ->
    s = t.
Proof.
  split; [exact (conj (scratch k sb s) I)|].
  intros t Run. cbn [step] in Run.
  destruct (bind_ok Run) as [opened [_ Result]]. destruct opened.
  - exact (False_rect _ (scratch_stop k sb s t Result)).
  - injection Result as Same. exact Same.
Qed.

(** The finder returns the caller's heap and locals intact. Its nonempty
    result has the hit or miss layout even without a logical name table. *)
Lemma found k pb s t mid :
  locals s 2 = fnvPair (locals s 0) (locals s 1) ->
  step P (exec P k) (packedFindCall "nnum_find" (W 0)) s = Ok (Normal,mid) ->
  step P (exec P k) (packedHit pb) mid = Ok (Normal,t) ->
  exists d, Miss (heap t) (locals t 0) (locals t 1) (locals t 6) d.
Proof.
  intros Hash Find Hit. cbn [packedFindCall step evalArgs evalE bind] in Find.
  rewrite Hash in Find.
  destruct (invoke P (exec P k) "nnum_find"
    [W 0;locals s 0;locals s 1;fnvPair (locals s 0) (locals s 1)] s)
    as [[xs next]|err] eqn:Run; cbn [bind] in Find; [|discriminate Find].
  injection Find as Same. subst mid.
  destruct (checker_nnum_find_execution _ _ _ _ _ _ _ _ Run) as [Probe [Back Full]].
  subst next. rewrite number_find_probe_hash in Probe.
  rewrite Probe in Full. unfold nameNumberProbe,storeProbe,probe in Full.
  destruct (AguaLPendingPinAnon.shape _ _ _ _ _ _ _ _ _ _ Full)
    as [(i & j & d & Yes)|(j & d & No)].
  - unfold nameNumberProbe,storeProbe,probe in Probe. rewrite Probe,Yes in Hit.
    rewrite packed_hit_one in Hit by reflexivity. discriminate Hit.
  - unfold nameNumberProbe,storeProbe,probe in Probe. rewrite Probe,No in Hit.
    rewrite packed_hit_zero in Hit by reflexivity.
    injection Hit as Result. subst t. exists d. exact No.
Qed.

Lemma intern k pb sb s :
  Safe k (numberInternBody "nnum_find" "nnum_push" pb sb) s.
Proof.
  split; [exact I|]. intros start Init.
  change (Ok (Normal,setLoc s 2 (fnvPair (locals s 0) (locals s 1))) = Ok (Normal,start)) in Init.
  injection Init as Same. subst start.
  split; [apply usual;reflexivity|]. intros mid Find.
  split; [apply usual;reflexivity|]. intros ready Hit.
  destruct (found k pb (setLoc s 2 (fnvPair (locals s 0) (locals s 1)))
    ready mid eq_refl Find Hit) as [d Probe].
  destruct (cold k sb ready) as [Guarded Same]. split; [exact Guarded|].
  intros after Branch. specialize (Same after Branch). subst after.
  split; [|intros;exact I].
  intros vs Args _ tail Eq. subst vs. cbn [evalArgs evalE bind] in Args.
  injection Args as Values. subst tail.
  exists (locals ready 0),(locals ready 1),(locals ready 6),d. exact (conj eq_refl Probe).
Qed.

Lemma bodies : AguaLPendingPinGuarded.Bodies Guard "nnum_push".
Proof.
  intros f fd k m xs Lookup. destruct (String.eqb f "intern_nnum") eqn:E.
  - apply String.eqb_eq in E. subst f. rewrite checker_intern_nnum_lookup in Lookup.
    injection Lookup as Same. subst fd.
    exact (intern k (W 134217728) (W 2281701376) (State m (localsInit xs))).
  - exact (usual k _ _ (AguaLPendingPinGuarded.closed "nnum_push" "intern_nnum" P
      verified f fd Lookup E)).
Qed.

Theorem reached fuel initial owner k outputs args s tail :
  site fuel initial owner (Datatypes.S k) (Call outputs "nnum_push" args) s ->
  evalArgs args s = Ok (W 0 :: tail) ->
  exists pre num j d, tail = [pre;num;j] /\ Miss (heap s) pre num j d.
Proof.
  intros Path Args.
  exact (AguaLPendingPinGuarded.restrict Guard "nnum_push" other
    _ _ _ _ _ _ bodies Path _ Args eq_refl tail eq_refl).
Qed.

Theorem target fuel initial owner k outputs args s tail replies t y :
  site fuel initial owner (Datatypes.S k) (Call outputs "nnum_push" args) s ->
  evalArgs args s = Ok (W 0 :: tail) ->
  invoke P (exec P k) "nnum_push" (W 0 :: tail) s = Ok (replies,t) ->
  Observed y (heap s) -> Closed y -> Target CNum y (heap t).
Proof.
  intros Path Args Run [Before _] Off.
  destruct (reached _ _ _ _ _ _ _ _ Path Args)
    as (pre & num & j & d & Same & Probe). subst tail.
  pose proof (invariant_names _ _ _ Before) as Names.
  assert (Mode : nameScratchOpen (ng y) = false).
  { rewrite <- (proj1 (proj1 Names)).
    rewrite (proj1 (level_stores_observed _ _ (invariant_levels _ _ _ Before))). exact Off. }
  destruct (number_call_stores_persistent (ng y) P "nnum_push" k s pre num j d
    replies t (W 0) Names Mode Probe checker_nnum_push_lookup Run)
    as (_ & _ & Stores & _).
  exists (numberAfter (ng y) (heap s) false pre num (W 0)). split; [exact Stores|].
  apply name_graph_views_extend. unfold numberAfter. apply append_name_graph_extend.
Qed.
End AguaLPendingPinNumber.
Print Assumptions AguaLPendingPinNumber.verified AguaLPendingPinNumber.bodies
  AguaLPendingPinNumber.reached AguaLPendingPinNumber.target.
