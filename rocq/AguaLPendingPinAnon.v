(** At every reached nanon_push in the actual program, an insertion
    in tier zero uses the empty slot produced by nanon_find. The other
    tier can never supply a tier-zero argument. No table probe result
    or argument layout is assumed at the call site. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaProbe
  AguaLArenaStoreProbe AguaLArenaNullaryFind AguaLArenaFindReady
  AguaLArenaNullaryInternCode AguaLArenaNullaryInternControl
  AguaLArenaNameGraph AguaLArenaNamePhysical AguaLArenaNameStores
  AguaLArenaNameLevelInvariant AguaLArenaLevelStores AguaLArenaLevelPhysical
  AguaLArenaAnonCallAllDenotation AguaLArenaNameStorePost
  AguaLPendingLqPath AguaLPendingPinLiteral AguaLPendingGraphState
  AguaLPendingPinTargets AguaCheckerNullaryFind AguaCheckerNullaryPush
  AguaCheckerNullaryIntern AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaProbe
  AguaLArenaStoreProbe AguaLArenaNullaryFind AguaLArenaFindReady
  AguaLArenaNullaryInternCode AguaLArenaNullaryInternControl
  AguaLArenaNameGraph AguaLArenaNamePhysical AguaLArenaNameStores
  AguaLArenaNameLevelInvariant AguaLArenaLevelStores AguaLArenaLevelPhysical
  AguaLArenaAnonCallAllDenotation AguaLArenaNameStorePost
  AguaLPendingLqPath AguaLPendingPinLiteral AguaLPendingGraphState
  AguaLPendingPinTargets.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingPinAnon.
Local Notation P := AguaCheckerSourceProgram.

Definition Miss m j d :=
  storeProbe (constructorSchema CAnon) m (W 0) (fun _ => true) true (W 0) nullaryHash =
    [W 0;W 0;j;d].
Definition Guard (f:string) m (xs:list word) :=
  f = "nanon_push" -> forall tail, xs = W 0 :: tail ->
    exists j d, tail = [j] /\ Miss m j d.

Fixpoint plain c := match c with
  | Seq a b | Ite _ a b => plain a && plain b
  | While _ a => plain a
  | Call _ f _ => negb (String.eqb f "nanon_push")
  | _ => true
  end.

Fixpoint Scope (k:nat) c (s : state) : Prop := match c with
  | Seq a b => Scope k a s /\ forall mid,
      step P (exec P k) a s = Ok (Normal,mid) -> Scope k b mid
  | Ite _ a b => Scope k a s /\ Scope k b s
  | While _ a => plain a = true
  | Call _ f args => forall xs, evalArgs args s = Ok xs -> Guard f (heap s) xs
  | _ => True
  end.

Lemma usual k c s : plain c = true -> Scope k c s.
Proof.
  revert s. induction c as
    [|x e|a j e|a j e|a IHa b IHb|test a IHa b IHb|test a IHa|
     |es|xs f args|e|g e|a tier j e|dest di src si n|dest di src si n|
     x src j e classes|a tier j e];
    intros s Safe; cbn [plain] in Safe; cbn [Scope]; try exact I.
  - apply andb_true_iff in Safe as [A B].
    split; [exact (IHa _ A)|intros mid _; exact (IHb _ B)].
  - apply andb_true_iff in Safe as [A B]. exact (conj (IHa _ A) (IHb _ B)).
  - exact Safe.
  - intros values _ Same. subst f. rewrite String.eqb_refl in Safe. discriminate Safe.
Qed.

Definition checkAll (p:program) :=
  forallb (fun e => String.eqb (fst e) "intern_nanon" || plain (body (snd e))) p.
Lemma verified : checkAll P = true.
Proof. vm_compute. reflexivity. Qed.
Lemma closed p : checkAll p = true -> forall owner fd,
  lookup p owner = Some fd -> String.eqb owner "intern_nanon" = false ->
  plain (body fd) = true.
Proof.
  induction p as [|[key decl] rest IH]; intros Program owner fd Lookup No; [discriminate|].
  cbn [checkAll forallb fst snd] in Program. apply andb_true_iff in Program as [Head Tail].
  cbn [lookup] in Lookup. destruct (String.eqb owner key) eqn:E.
  - apply String.eqb_eq in E. subst owner. injection Lookup as Same. subst fd.
    rewrite No in Head. exact Head.
  - exact (IH Tail owner fd Lookup No).
Qed.

Local Opaque AguaCheckerSourceProgram.
Definition Bodies := forall f fd k m xs,
  lookup P f = Some fd -> Scope k (body fd) (State m (localsInit xs)).
Definition AtFuel n c s := match n with O => True | Datatypes.S k => Scope k c s end.

Theorem restrict fuel initial owner n c s :
  Bodies -> site fuel initial owner n c s -> AtFuel n c s.
Proof.
  intros Support Path. unfold site in Path. induction Path as
    [fd Lookup|owner k a b s Path IH|owner k a b s mid Path IH Prefix
    |owner k test a b s value Path IH Guard|owner k test a s Path IH Guard
    |owner k test a s mid Path IH Guard Body
    |owner k outputs f args s values fd Path IH Args Lookup].
  - destruct fuel as [|k]; [exact I|].
    exact (Support "intern_all_pins" fd k initial [] Lookup).
  - exact (proj1 IH).
  - exact (proj2 IH mid Prefix).
  - destruct value; [exact (proj1 IH)|exact (proj2 IH)].
  - exact (usual k a s IH).
  - destruct k; [exact I|exact IH].
  - destruct k as [|j]; [exact I|].
    exact (Support f fd j (heap s) values Lookup).
Qed.

Local Opaque invoke exec W U add nullaryHash.

Lemma one_ne_zero : W 1 <> W 0.
Proof.
  intro E. pose proof one_zero_eqb as H. rewrite E,X64Words.eqb_refl in H.
  discriminate H.
Qed.

(** A nonempty probe can only encode a hit or a miss, even before
    using a table invariant. Only the miss proceeds past nullaryHit. *)
Lemma shape fuel sl mt ex q b n r j d :
  let xs := probeFuel fuel sl mt ex q b n r j d in
  xs <> [] -> (exists i slot dist, xs = [W 1;i;slot;dist]) \/
              (exists slot dist, xs = [W 0;W 0;slot;dist]).
Proof.
  revert j d. induction fuel as [|k IH]; intros j d; cbn [probeFuel].
  - intro Bad. exact (False_rect _ (Bad eq_refl)).
  - destruct (U d <? U n)%Z; [|intro Bad;exact (False_rect _ (Bad eq_refl))].
    destruct (X64Words.eqb (probeValue sl b r j) (W 0)).
    + intro. right. exists j,d. reflexivity.
    + destruct (probeMatch sl mt ex q b r j).
      * intro. left. exists (sub (probeValue sl b r j) (W 1)),j,d. reflexivity.
      * exact (IH _ _).
Qed.

Lemma normal_tail k c d s t :
  step P (exec P k) (Seq c d) s = Ok (Normal,t) ->
  exists mid, step P (exec P k) d mid = Ok (Normal,t).
Proof.
  cbn [step]. intro Run. destruct (bind_ok Run) as [[flag mid] [_ Rest]].
  destruct flag; [exists mid;exact Rest|discriminate Rest|discriminate Rest].
Qed.

Lemma scratch_stop k s t :
  step P (exec P k) (nullaryScratch "nanon_find" "nanon_push") s <> Ok (Normal,t).
Proof.
  intro Run.
  destruct (normal_tail _ _ _ _ _ Run) as [a A].
  destruct (normal_tail _ _ _ _ _ A) as [b B].
  destruct (normal_tail _ _ _ _ _ B) as [c C].
  rewrite nullary_return in C. discriminate C.
Qed.

Lemma scratch k s : Scope k (nullaryScratch "nanon_find" "nanon_push") s.
Proof.
  split; [apply usual;reflexivity|].
  intros a _. split; [apply usual;reflexivity|].
  intros b _. split; [|intros;exact I].
  intros vs Args _ tail Equal. subst vs.
  cbn [evalArgs evalE bind] in Args.
  pose proof (f_equal (fun r => match r with Ok l => hd (W 0) l | Error _ => W 0 end)
    Args) as Bad.
  exact (False_rect _ (one_ne_zero Bad)).
Qed.

Lemma cold k s :
  Scope k (Ite nullaryOpen (nullaryScratch "nanon_find" "nanon_push") Skip) s /\
  forall t, step P (exec P k)
    (Ite nullaryOpen (nullaryScratch "nanon_find" "nanon_push") Skip) s = Ok (Normal,t) ->
    s = t.
Proof.
  split; [exact (conj (scratch k s) I)|].
  intros t Run. cbn [step] in Run.
  destruct (bind_ok Run) as [opened [_ Result]]. destruct opened.
  - exact (False_rect _ (scratch_stop k s t Result)).
  - injection Result as Same. exact Same.
Qed.

Lemma found k s t mid :
  locals s 0 = nullaryHash ->
  step P (exec P k) (nullaryFindCall "nanon_find" (W 0)) s = Ok (Normal,mid) ->
  step P (exec P k) (nullaryHit (W 0)) mid = Ok (Normal,t) ->
  exists d, Miss (heap t) (locals t 4) d.
Proof.
  intros Hash Find Hit. cbn [nullaryFindCall step evalArgs evalE bind] in Find.
  rewrite Hash in Find.
  destruct (invoke P (exec P k) "nanon_find" [W 0;nullaryHash] s)
    as [[xs next]|err] eqn:Run; cbn [bind] in Find; [|discriminate Find].
  injection Find as Same. subst mid.
  destruct (checker_nanon_find_execution _ _ _ _ _ _ Run) as [Probe [Back Full]].
  subst next.
  rewrite Probe in Full. unfold nullaryProbe,probe in Full.
  destruct (shape _ _ _ _ _ _ _ _ _ _ Full) as [(i & j & d & Yes)|(j & d & No)].
  - unfold nullaryProbe,probe in Probe. rewrite Probe,Yes in Hit. rewrite nullary_hit_one in Hit by reflexivity. discriminate Hit.
  - unfold nullaryProbe,probe in Probe. rewrite Probe,No in Hit. rewrite nullary_hit_zero in Hit by reflexivity.
    injection Hit as Result. subst t. exists d. exact No.
Qed.

Lemma intern k s : Scope k (nullaryInternBody "nanon_find" "nanon_push") s.
Proof.
  split; [exact I|]. intros start Init. cbn [step evalE bind] in Init.
  injection Init as Same. subst start.
  split; [apply usual;reflexivity|]. intros mid Find.
  split; [apply usual;reflexivity|]. intros ready Hit.
  destruct (found k (setLoc s 0 nullaryHash) ready mid eq_refl Find Hit) as [d Probe].
  destruct (cold k ready) as [Guarded Same]. split; [exact Guarded|].
  intros after Branch. specialize (Same after Branch). subst after.
  split; [|intros;exact I].
  intros vs Args _ tail Eq. subst vs. cbn [evalArgs evalE bind] in Args.
  injection Args as Values. subst tail. exists (locals ready 4),d. exact (conj eq_refl Probe).
Qed.

Lemma bodies : Bodies.
Proof.
  intros f fd k m xs Lookup. destruct (String.eqb f "intern_nanon") eqn:E.
  - apply String.eqb_eq in E. subst f. rewrite checker_intern_nanon_lookup in Lookup.
    injection Lookup as Same. subst fd. exact (intern k _).
  - exact (usual k _ _ (closed _ verified f fd Lookup E)).
Qed.

Theorem reached fuel initial owner k outputs args s tail :
  site fuel initial owner (Datatypes.S k) (Call outputs "nanon_push" args) s ->
  evalArgs args s = Ok (W 0 :: tail) ->
  exists j d, tail = [j] /\ Miss (heap s) j d.
Proof.
  intros Path Args. exact (restrict _ _ _ _ _ _ bodies Path _ Args eq_refl tail eq_refl).
Qed.

Theorem target fuel initial owner k outputs args s tail replies t y :
  site fuel initial owner (Datatypes.S k) (Call outputs "nanon_push" args) s ->
  evalArgs args s = Ok (W 0 :: tail) ->
  invoke P (exec P k) "nanon_push" (W 0 :: tail) s = Ok (replies,t) ->
  Observed y (heap s) -> Closed y -> Target CAnon y (heap t).
Proof.
  intros Path Args Run [Before _] Off.
  destruct (reached _ _ _ _ _ _ _ _ Path Args) as (j & d & Same & Probe). subst tail.
  pose proof (invariant_names _ _ _ Before) as Names.
  assert (Mode : nameScratchOpen (ng y) = false).
  { rewrite <- (proj1 (proj1 Names)).
    rewrite (proj1 (level_stores_observed _ _ (invariant_levels _ _ _ Before))). exact Off. }
  destruct (anon_call_all_denotes_persistent (ng y) P "nanon_push" k checker_nanon_push_growth
    s j d replies t Names Mode Probe checker_nanon_push_lookup Run)
    as (_ & _ & graph & Extend & Stores & _).
  exists graph. exact (conj Stores Extend).
Qed.
End AguaLPendingPinAnon.
Print Assumptions AguaLPendingPinAnon.verified AguaLPendingPinAnon.bodies
  AguaLPendingPinAnon.reached AguaLPendingPinAnon.target.
