(** A reached persistent nstr_push carries the result of the actual
    lit_hash and prefix FNV step, and the vacant slot of nstr_find.
    The store update and old views do not require a parent denotation. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaProbe
  AguaLArenaStoreProbe AguaLArenaNameGraph AguaLArenaNamePhysical
  AguaLArenaNameGraphExtension AguaLArenaNameGraphAppend AguaLArenaNameStores
  AguaLArenaNameLevelInvariant AguaLArenaLevelStores AguaLArenaLevelPhysical
  AguaLArenaNamePoolBytes AguaLArenaNameStringHash AguaLArenaNameStringRelation
  AguaLArenaStringFindReady AguaLArenaStringInternCode AguaLArenaStringInternHash
  AguaLArenaStringInternControl AguaLArenaStringCallStores AguaLArenaStringFreshDenotation
  AguaLPendingPinLiteral AguaLPendingGraphState AguaLPendingPinTargets
  AguaLPendingPinAnon AguaLPendingPinGuarded AguaCheckerStringRead
  AguaCheckerStringFind AguaCheckerStringPush AguaCheckerStringIntern AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaProbe
  AguaLArenaStoreProbe AguaLArenaNameGraph AguaLArenaNamePhysical
  AguaLArenaNameGraphExtension AguaLArenaNameGraphAppend AguaLArenaNameStores
  AguaLArenaNameLevelInvariant AguaLArenaLevelStores AguaLArenaLevelPhysical
  AguaLArenaNamePoolBytes AguaLArenaNameStringHash AguaLArenaNameStringRelation
  AguaLArenaStringFindReady AguaLArenaStringInternCode AguaLArenaStringInternHash
  AguaLArenaStringInternControl AguaLArenaStringCallStores AguaLArenaStringFreshDenotation
  AguaLPendingPinLiteral AguaLPendingGraphState AguaLPendingPinTargets.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingPinString.
Local Notation P := AguaCheckerSourceProgram.

Definition Miss m tail := exists pre o l h j d,
  tail = [pre;o;l;h;j] /\ h = nameStringHash pre (namePoolBytes m o l) /\
  nameStringProbe m (W 0) pre o l = [W 0;W 0;j;d].
Definition Guard (f:string) m (xs:list word) :=
  f = "nstr_push" -> forall tail, xs = W 0 :: tail -> Miss m tail.

Lemma other f m vs : String.eqb f "nstr_push" = false -> Guard f m vs.
Proof. intros No Same. subst f. rewrite String.eqb_refl in No. discriminate No. Qed.
Lemma verified : AguaLPendingPinGuarded.checkAll "nstr_push" "intern_nstr" P = true.
Proof. vm_compute. reflexivity. Qed.

Local Notation Scoped := (AguaLPendingPinGuarded.Scope Guard "nstr_push").
Local Notation usual := (AguaLPendingPinGuarded.usual Guard "nstr_push" other).
Local Opaque AguaCheckerSourceProgram invoke exec W U add nameStringHash namePoolBytes.

Lemma scratch_stop k sb s t :
  step P (exec P k) (stringScratch "nstr_find" "nstr_push" sb) s <> Ok (Normal,t).
Proof.
  intro Run.
  destruct (AguaLPendingPinAnon.normal_tail _ _ _ _ _ Run) as [a A].
  destruct (AguaLPendingPinAnon.normal_tail _ _ _ _ _ A) as [b B].
  destruct (AguaLPendingPinAnon.normal_tail _ _ _ _ _ B) as [c C].
  rewrite string_return in C. discriminate C.
Qed.

Lemma scratch k sb s : Scoped k (stringScratch "nstr_find" "nstr_push" sb) s.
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
  Scoped k (Ite stringOpen (stringScratch "nstr_find" "nstr_push" sb) Skip) s /\
  forall t, step P (exec P k)
    (Ite stringOpen (stringScratch "nstr_find" "nstr_push" sb) Skip) s = Ok (Normal,t) ->
    s = t.
Proof.
  split; [exact (conj (scratch k sb s) I)|].
  intros t Run. cbn [step] in Run.
  destruct (bind_ok Run) as [opened [_ Result]]. destruct opened.
  - exact (False_rect _ (scratch_stop k sb s t Result)).
  - injection Result as Same. exact Same.
Qed.

Lemma found k pb s mid t :
  locals s 3 = nameStringHash (locals s 0) (namePoolBytes (heap s) (locals s 1) (locals s 2)) ->
  step P (exec P k) (stringFindCall "nstr_find" (W 0)) s = Ok (Normal,mid) ->
  step P (exec P k) (stringHit pb) mid = Ok (Normal,t) ->
  Miss (heap t) [locals t 0;locals t 1;locals t 2;locals t 3;locals t 7].
Proof.
  intros Hash Find Hit. cbn [stringFindCall step evalArgs evalE bind] in Find.
  destruct (invoke P (exec P k) "nstr_find" [W 0;locals s 0;locals s 1;locals s 2;locals s 3] s)
    as [[xs next]|err] eqn:Run; cbn [bind] in Find; [|discriminate Find].
  injection Find as Same. subst mid.
  destruct (checker_nstr_find_execution _ _ _ _ _ _ _ _ _ Run) as [Probe [Back Full]].
  subst next. rewrite Probe in Full. unfold stringFindProbe,storeProbe,probe in Full.
  destruct (AguaLPendingPinAnon.shape _ _ _ _ _ _ _ _ _ _ Full)
    as [(i & j & d & Yes)|(j & d & No)].
  - assert (Values : xs = [W 1;i;j;d]) by (rewrite Probe; exact Yes).
    rewrite Values in Hit. rewrite string_hit_one in Hit by reflexivity. discriminate Hit.
  - assert (Values : xs = [W 0;W 0;j;d]) by (rewrite Probe; exact No).
    rewrite Values in Hit. rewrite string_hit_zero in Hit by reflexivity.
    injection Hit as Result. subst t. rewrite Hash,string_find_probe_hash in Probe.
    exists (locals s 0),(locals s 1),(locals s 2),(locals s 3),j,d.
    exact (conj eq_refl (conj Hash (eq_trans (eq_sym Probe) Values))).
Qed.

Lemma intern k pb sb s : Scoped k (stringInternBody "lit_hash" "nstr_find" "nstr_push" pb sb) s.
Proof.
  split; [apply usual;reflexivity|]. intros start Init.
  destruct (string_intern_hash P "lit_hash" k s Normal start checker_lit_hash_lookup Init)
    as [_ Same]. subst start.
  split; [apply usual;reflexivity|]. intros mid Find.
  split; [apply usual;reflexivity|]. intros ready Hit.
  pose proof (found k pb (stringInternHashState s) mid ready eq_refl Find Hit) as Probe.
  destruct (cold k sb ready) as [Guarded Same]. split; [exact Guarded|].
  intros after Branch. specialize (Same after Branch). subst after.
  split; [|intros;exact I].
  intros vs Args _ tail Eq. subst vs. cbn [evalArgs evalE bind] in Args.
  injection Args as Values. subst tail. exact Probe.
Qed.

Lemma bodies : AguaLPendingPinGuarded.Bodies Guard "nstr_push".
Proof.
  intros f fd k m xs Lookup. destruct (String.eqb f "intern_nstr") eqn:E.
  - apply String.eqb_eq in E. subst f. rewrite checker_intern_nstr_lookup in Lookup.
    injection Lookup as Same. subst fd. exact (intern k (W 67108864) (W 2214592512) _).
  - exact (usual k _ _ (AguaLPendingPinGuarded.closed "nstr_push" "intern_nstr" P verified f fd Lookup E)).
Qed.

Theorem reached fuel initial owner k outputs args s tail :
  site fuel initial owner (Datatypes.S k) (Call outputs "nstr_push" args) s ->
  evalArgs args s = Ok (W 0 :: tail) ->
  Miss (heap s) tail.
Proof.
  intros Path Args.
  exact (AguaLPendingPinGuarded.restrict Guard "nstr_push" other _ _ _ _ _ _ bodies Path
    _ Args eq_refl tail eq_refl).
Qed.

Theorem target fuel initial owner k outputs args s tail replies t y :
  site fuel initial owner (Datatypes.S k) (Call outputs "nstr_push" args) s ->
  evalArgs args s = Ok (W 0 :: tail) ->
  invoke P (exec P k) "nstr_push" (W 0 :: tail) s = Ok (replies,t) ->
  Observed y (heap s) -> Closed y -> Target CStr y (heap t).
Proof.
  intros Path Args Run [Before _] Off.
  destruct (reached _ _ _ _ _ _ _ _ Path Args) as (pre & o & l & h & j & d & Same & Hash & Probe).
  subst tail. pose proof (invariant_names _ _ _ Before) as Names.
  assert (Mode : nameScratchOpen (ng y) = false).
  { rewrite <- (proj1 (proj1 Names)).
    rewrite (proj1 (level_stores_observed _ _ (invariant_levels _ _ _ Before))). exact Off. }
  destruct (string_call_stores_persistent (ng y) P "nstr_push" k s pre o l h j d replies t (W 0)
    Names Mode Hash Probe checker_nstr_push_lookup Run) as (_ & _ & Stores & _).
  exists (stringAfter (ng y) (heap s) false pre (namePoolBytes (heap s) o l) (W 0)).
  split; [exact Stores|].
  apply name_graph_views_extend. unfold stringAfter. apply append_name_graph_extend.
Qed.
End AguaLPendingPinString.
Print Assumptions AguaLPendingPinString.verified AguaLPendingPinString.bodies
  AguaLPendingPinString.reached AguaLPendingPinString.target.
