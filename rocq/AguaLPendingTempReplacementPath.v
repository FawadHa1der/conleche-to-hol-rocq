(** Every memo replacement argument comes from the two-word ls_node
    read in inst_lp_core. Until the receiving call only the row is
    tracked. Its physical contents are checked at that call. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat
  ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLPendingLqPath AguaLPendingPinReadLevel
  AguaLPendingTempRoute AguaLPendingTempListRead AguaLPendingTempSubPath
  AguaLPendingTempSliceCalls AguaLPendingTempRulePath AguaLPendingTempReplacementRows
  AguaLPendingTempReplacementRead AguaLPendingTempReplacementCode
  AguaCheckerSourcePart024 AguaCheckerSourcePart043 AguaCheckerSourcePart047
  AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLPendingLqPath AguaLPendingTempReplacementCode.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingTempReplacementPath.
Local Notation P := AguaCheckerSourceProgram.
Local Notation size := AguaLPendingTempSliceCalls.size.

Lemma start_code : lookup P "inst_lp_core" = Some AguaCheckerSourceFn0788.
Proof. reflexivity. Qed.
Lemma memo_code : lookup P "sl_memo" = Some AguaCheckerSourceFn1515.
Proof. reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram W U run exec invoke ld64 X64Words.eqb.

Definition Input f s := wanted f = true -> Holds (index f) s.
Fixpoint Scope (k:nat) (c:stmt) (s:state) {struct c} : Prop := match c with
  | Seq a b => Scope k a s /\ forall t, step P (exec P k) a s = Ok (Normal,t) -> Scope k b t
  | Ite _ a b => Scope k a s /\ Scope k b s
  | While _ a => forall j u, Scope j a u
  | Call _ f es => forall vs, evalArgs es s = Ok vs -> Input f (State (heap s) (localsInit vs))
  | _ => True
  end.
Lemma plain k c s : quiet c = true -> Scope k c s.
Proof.
  revert k s. induction c as
    [|x e|a j e|a j e|a IHa b IHb|test a IHa b IHb|test a IHa|
     |es|xs f args|e|g e|a tier j e|dest di src si n|dest di src si n|
     x src j e classes|a tier j e]; intros k s Safe;cbn [quiet] in Safe;cbn [Scope];try exact I.
  - apply andb_true_iff in Safe as [A B]. split;[exact (IHa k s A)|intros t _;exact (IHb k t B)].
  - apply andb_true_iff in Safe as [A B]. exact (conj (IHa k s A) (IHb k s B)).
  - intros j u. exact (IHa _ _ Safe).
  - intros vs _ Yes. rewrite Yes in Safe. discriminate.
Qed.
Lemma routed x k c s : routes x c = true -> Holds x s -> Scope k c s.
Proof.
  revert s. induction c as
    [|j e|a i e|a i e|a IHa b IHb|test a IHa b IHb|test a IHa|
     |es|xs f args|e|g e|a tier i e|dest di src si n|dest di src si n|
     j src i e classes|a tier i e]; intros s Safe Before;cbn [routes] in Safe;
    try discriminate Safe;cbn [Scope];try exact I.
  - apply andb_true_iff in Safe as [A B]. split;[exact (IHa _ A Before)|].
    intros t Run. exact (IHb _ B (AguaLPendingTempReplacementCode.prefix x k a s t A Before Run)).
  - apply andb_true_iff in Safe as [A B]. exact (conj (IHa _ A Before) (IHb _ B Before)).
  - intros vs Args Yes. apply andb_true_iff in Safe as [_ Pass]. rewrite Yes in Pass.
    exact (passed _ _ _ _ _ Pass Args Before).
Qed.
Lemma start k s : Scope k (body AguaCheckerSourceFn0788) s.
Proof.
  cbn [body AguaCheckerSourceFn0788].
  split;[apply plain;reflexivity|]. intros t _.
  split;[apply plain;reflexivity|]. intros u _.
  split;[apply plain;reflexivity|]. intros v Node.
  destruct (AguaLPendingPinReadLevel.called _ _ _ _ _ _ Node)
    as (xs & vs & a & Eval & Call & Last).
  change (Ok [locals u 2] = Ok xs) in Eval. injection Eval as Eq. subst xs v.
  destruct (AguaLPendingTempReplacementRead.read k u (locals u 2) vs a Call) as [Same Saved].
  subst a. apply (routed 4%nat);[reflexivity|exact Saved].
Qed.
Lemma bodies o fd k s : lookup P o = Some fd -> Input o s -> Scope k (body fd) s.
Proof.
  intros Lookup Arg. pose proof (AguaLPendingTempReplacementCode.closed _
    AguaLPendingTempReplacementCode.checked _ _ Lookup) as Safe.
  unfold accept in Safe. destruct (carry o) eqn:Carry.
  - apply (routed (index o));[exact Safe|]. apply Arg. unfold wanted. now rewrite Carry.
  - apply orb_true_iff in Safe as [First|Other];[|exact (plain _ _ _ Other)].
    apply String.eqb_eq in First. subst o. rewrite start_code in Lookup.
    injection Lookup as Eq. subst fd. apply start.
Qed.

(** The two memo bodies are sequences. A reachability step inside
    either body therefore cannot be mistaken for a new entry. *)
Definition Memo owner s :=
  (owner = "sl_memo" -> Holds 3 s) /\ (owner = "sls_memo" -> Holds 3 s).
Definition Entry owner c s := forall fd, lookup P owner = Some fd ->
  (size c < size (body fd))%nat \/ (c = body fd /\ Memo owner s).
Lemma smaller owner c s d t :
  Entry owner c s -> (size d < size c)%nat -> Entry owner d t.
Proof.
  intros Start Less fd Find. left.
  destruct (Start _ Find) as [Lt|[Eq _]];[exact (Nat.lt_trans _ _ _ Less Lt)|now rewrite <- Eq].
Qed.
Lemma iterate owner test c s t :
  Entry owner (While test c) s -> Entry owner (While test c) t.
Proof.
  intros Start fd Find. destruct (Start _ Find) as [Lt|[Eq _]];[left;exact Lt|].
  right. split;[exact Eq|]. split;intro Who;subst owner.
  - rewrite memo_code in Find. injection Find as Same. subst fd. discriminate Eq.
  - rewrite AguaLPendingTempSliceCalls.sls_memo_code in Find.
    injection Find as Same. subst fd. discriminate Eq.
Qed.
Lemma at_body owner fd s :
  Entry owner (body fd) s -> lookup P owner = Some fd -> Memo owner s.
Proof.
  intros Start Find. destruct (Start _ Find) as [Lt|[_ Arg]].
  - exact (False_rect _ (Nat.lt_irrefl _ Lt)).
  - exact Arg.
Qed.
Definition At n c s := match n with O => True | Datatypes.S k => Scope k c s end.
Lemma enter f n fd s :
  lookup P f = Some fd -> Input f s -> At n (body fd) s /\ Entry f (body fd) s.
Proof.
  intros Lookup Args. split.
  - destruct n as [|k];[exact I|exact (bodies _ _ _ _ Lookup Args)].
  - intros d Find. rewrite Lookup in Find. injection Find as Same. subst d.
    right. split;[reflexivity|]. split;intro Who;subst f;exact (Args eq_refl).
Qed.

Section Root.
Variable root : string.
Variable fuel : nat.
Variable actual : list word.
Variable initial : mem.
Local Notation site := (Reach root fuel actual initial).
Hypothesis Other : wanted root = false.
Lemma path owner n c s : site owner n c s -> At n c s /\ Entry owner c s.
Proof.
  intro Path. induction Path as
    [fd Lookup|owner k a b s Path IH|owner k a b s mid Path IH Prefix
    |owner k test a b s value Path IH Guard|owner k test a s Path IH Guard
    |owner k test a s mid Path IH Guard Body
    |owner k outputs f args s values fd Path IH Args Lookup].
  - refine (enter _ _ _ _ Lookup _). intro Yes. rewrite Other in Yes. discriminate.
  - split;[exact (proj1 (proj1 IH))|].
    refine (smaller _ _ _ _ _ (proj2 IH) _). cbn [AguaLPendingTempSliceCalls.size]. lia.
  - split;[exact (proj2 (proj1 IH) mid Prefix)|].
    refine (smaller _ _ _ _ _ (proj2 IH) _). cbn [AguaLPendingTempSliceCalls.size]. lia.
  - split.
    + destruct value;[exact (proj1 (proj1 IH))|exact (proj2 (proj1 IH))].
    + refine (smaller _ _ _ _ _ (proj2 IH) _). destruct value;cbn [AguaLPendingTempSliceCalls.size];lia.
  - split;[exact (proj1 IH k s)|].
    refine (smaller _ _ _ _ _ (proj2 IH) _). cbn [AguaLPendingTempSliceCalls.size]. lia.
  - split;[destruct k;[exact I|exact (proj1 IH)]|exact (iterate _ _ _ _ _ (proj2 IH))].
  - exact (enter _ _ _ _ Lookup (proj1 IH _ Args)).
Qed.

Definition Reads :=
  (forall k s, site "sl_memo" (Datatypes.S k) (body AguaCheckerSourceFn1515) s ->
    AguaLPendingTempListRead.Lists (heap s)) /\
  (forall k s, site "sls_memo" (Datatypes.S k) (body AguaCheckerSourceFn1525) s ->
    AguaLPendingTempListRead.Lists (heap s)) /\
  (forall k s, site "rec_fire_levels" (Datatypes.S k) (body AguaCheckerSourceFn1397) s ->
    AguaLPendingTempListRead.Lists (heap s)).
Theorem reads : Reads -> AguaLPendingTempRulePath.Reads root fuel actual initial.
Proof.
  intros (X & Y & Z). split.
  - intros k s Path. exact (AguaLPendingTempReplacementRead.recover _ _ _ (X _ _ Path)
      (proj1 (at_body _ _ _ (proj2 (path _ _ _ _ Path)) memo_code) eq_refl)).
  - split;[|exact Z]. intros k s Path. split;[exact (Y _ _ Path)|].
    exact (AguaLPendingTempReplacementRead.recover _ _ _ (Y _ _ Path)
      (proj2 (at_body _ _ _ (proj2 (path _ _ _ _ Path)) AguaLPendingTempSliceCalls.sls_memo_code) eq_refl)).
Qed.
End Root.
End AguaLPendingTempReplacementPath.
Print Assumptions AguaLPendingTempReplacementPath.reads.
