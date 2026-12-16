(** Unary pin insertions. The only tier-zero call after the two hit
    tests takes its slot from the actual persistent lookup. The scratch
    branch pushes a distinct tier and cannot terminate normally. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLBceLoads
  AguaLArenaProbe AguaLArenaGrowHash AguaLArenaFindRenaming
  AguaLArenaKeyedProbe AguaLArenaKeyedFindCall
  AguaLArenaWordInternCode AguaLArenaWordInternControl
  AguaLPendingPinLiteral AguaLPendingPinAnon AguaLPendingPinGuarded
  AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLBceLoads
  AguaLArenaProbe AguaLArenaGrowHash AguaLArenaFindRenaming
  AguaLArenaKeyedProbe AguaLArenaKeyedFindCall
  AguaLArenaWordInternCode AguaLArenaWordInternControl
  AguaLPendingPinLiteral AguaLPendingPinGuarded.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingPinUnary.
Local Notation P := AguaCheckerSourceProgram.
Local Opaque AguaCheckerSourceProgram invoke exec W U add.

Definition Miss sa m key j d :=
  keyedProbe sa m (W 0) (fnvWord key) key = [W 0;W 0;j;d].

Section Word.
Variables (sa : nat) (findName pushName : string).
Definition Guard (f:string) m (xs:list word) :=
  f = pushName -> forall tail, xs = W 0 :: tail ->
    exists key j d, tail = [key;j] /\ Miss sa m key j d.
Lemma other : forall f m vs, String.eqb f pushName = false -> Guard f m vs.
Proof. intros f m vs No Same. subst f. rewrite String.eqb_refl in No. discriminate No. Qed.

Lemma scratch_stop k s t sb :
  step P (exec P k) (wordScratch findName pushName sb) s <> Ok (Normal,t).
Proof.
  intro Run.
  destruct (AguaLPendingPinAnon.normal_tail _ _ _ _ _ Run) as [a A].
  destruct (AguaLPendingPinAnon.normal_tail _ _ _ _ _ A) as [b B].
  destruct (AguaLPendingPinAnon.normal_tail _ _ _ _ _ B) as [c C].
  rewrite word_return in C. discriminate C.
Qed.

Lemma scratch k s sb :
  String.eqb findName pushName = false ->
  Scope Guard pushName k (wordScratch findName pushName sb) s.
Proof.
  intro Ne.
  split; [apply (usual Guard pushName other);exact (f_equal negb Ne)|].
  intros a _. split; [apply (usual Guard pushName other);reflexivity|].
  intros b _. split; [|intros;exact I].
  intros vs Args _ tail Equal. subst vs.
  cbn [evalArgs evalE bind] in Args.
  pose proof (f_equal (fun r => match r with Ok l => hd (W 0) l | Error _ => W 0 end)
    Args) as Bad.
  exact (False_rect _ (AguaLPendingPinAnon.one_ne_zero Bad)).
Qed.

Lemma cold k s sb :
  String.eqb findName pushName = false ->
  Scope Guard pushName k (Ite wordOpen (wordScratch findName pushName sb) Skip) s /\
  forall t, step P (exec P k)
    (Ite wordOpen (wordScratch findName pushName sb) Skip) s = Ok (Normal,t) ->
    s = t.
Proof.
  intro Ne. split; [exact (conj (scratch k s sb Ne) I)|].
  intros t Run. cbn [step] in Run.
  destruct (bind_ok Run) as [opened [_ Result]]. destruct opened.
  - exact (False_rect _ (scratch_stop k s t sb Result)).
  - injection Result as Same. exact Same.
Qed.

Lemma found k s t mid pb :
  lookup P findName = Some (exactKeyedFind sa 1) ->
  locals s 1 = fnvWord (locals s 0) ->
  step P (exec P k) (wordFindCall findName (W 0)) s = Ok (Normal,mid) ->
  step P (exec P k) (wordHit pb) mid = Ok (Normal,t) ->
  exists d, Miss sa (heap t) (locals t 0) (locals t 5) d.
Proof.
  intros Lookup Hash Find Hit. cbn [wordFindCall step evalArgs evalE bind] in Find.
  rewrite Hash in Find.
  destruct (invoke P (exec P k) findName [W 0;locals s 0;fnvWord (locals s 0)] s)
    as [[xs next]|err] eqn:Run; cbn [bind] in Find; [|discriminate Find].
  injection Find as Same. subst mid.
  destruct (keyed_find_invoke P findName sa 1 k s (W 0) [locals s 0]
    (fnvWord (locals s 0)) xs next eq_refl Lookup Run) as [Probe [Back Full]].
  subst next.
  rewrite Probe in Full. unfold keyedProbe,probe in Full.
  destruct (AguaLPendingPinAnon.shape _ _ _ _ _ _ _ _ _ _ Full)
    as [(i & j & d & Yes)|(j & d & No)].
  - unfold keyedProbe,probe in Probe. rewrite Probe,Yes in Hit.
    rewrite word_hit_one in Hit by reflexivity. discriminate Hit.
  - unfold keyedProbe,probe in Probe. rewrite Probe,No in Hit.
    rewrite word_hit_zero in Hit by reflexivity.
    injection Hit as Result. subst t. exists d. exact No.
Qed.

Lemma intern k s pb sb :
  String.eqb findName pushName = false ->
  lookup P findName = Some (exactKeyedFind sa 1) ->
  Scope Guard pushName k (wordInternBody findName pushName pb sb) s.
Proof.
  intros Ne Lookup. split; [exact I|]. intros start Init.
  change (Ok (Normal,setLoc s 1 (fnvWord (locals s 0))) = Ok (Normal,start)) in Init.
  injection Init as Same. subst start.
  split; [apply (usual Guard pushName other); exact (f_equal negb Ne)|]. intros mid Find.
  split; [apply (usual Guard pushName other);reflexivity|]. intros ready Hit.
  destruct (found k (setLoc s 1 (fnvWord (locals s 0))) ready mid pb Lookup eq_refl Find Hit)
    as [d Probe].
  destruct (cold k ready sb Ne) as [Guarded Eq]. split; [exact Guarded|].
  intros after Branch. specialize (Eq after Branch). subst after.
  split; [|intros;exact I].
  intros vs Args _ tail E. subst vs. cbn [evalArgs evalE bind] in Args.
  injection Args as Values. subst tail.
  exists (locals ready 0),(locals ready 5),d. exact (conj eq_refl Probe).
Qed.

Theorem reached caller pb sb fuel initial owner k outputs args s tail :
  checkAll pushName caller P = true ->
  String.eqb findName pushName = false ->
  lookup P caller = Some (exactWordIntern findName pushName pb sb) ->
  lookup P findName = Some (exactKeyedFind sa 1) ->
  site fuel initial owner (Datatypes.S k) (Call outputs pushName args) s ->
  evalArgs args s = Ok (W 0 :: tail) ->
  exists key j d, tail = [key;j] /\ Miss sa (heap s) key j d.
Proof.
  intros Checked Ne Code Find Path Args.
  assert (All : Bodies Guard pushName).
  { intros f fd n m xs Lookup. destruct (String.eqb f caller) eqn:E.
    - apply String.eqb_eq in E. subst f. rewrite Code in Lookup.
      injection Lookup as Same. subst fd. exact (intern n _ pb sb Ne Find).
    - exact (usual Guard pushName other n (body fd) _
        (closed pushName caller P Checked f fd Lookup E)). }
  exact (restrict Guard pushName other _ _ _ _ _ _ All Path _ Args eq_refl tail eq_refl).
Qed.
End Word.
End AguaLPendingPinUnary.
Print Assumptions AguaLPendingPinUnary.reached.
