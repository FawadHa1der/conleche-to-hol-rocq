(** Use the pre-reservation IW vector to justify the width of
    every store executed by iw_pool. The proof also covers
    stores reached before a failing recursive call. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaSchemaArrays AguaLArenaSlots AguaLArenaPool
  AguaLArenaPromotionList AguaLFrontIdGet AguaLPendingScratchPool
  AguaCheckerSourceProgram AguaLPendingPoolLists AguaCheckerSourcePart047
  AguaCheckerSourcePart048 AguaLPendingPersistentCode AguaLPendingWorkerPoolCursor
  AguaLPendingTempListPublish AguaLPendingTempListCopy AguaLPendingTempListFresh
  AguaLPendingTempHandles AguaLPendingLqPath
  AguaLAbiLayout AguaLPendingSliceHandoff AguaLPendingPinReadLevel AguaLPendingTempListAfterIw
  AguaLPendingTempListScratchIwCopy AguaLPendingTempListScratchIwArgs AguaLPendingTempListScratchIwParam
  AguaCheckerSourcePart025 AguaCheckerSourcePart027.
Import AguaLAbiLayout AguaLPendingLqPath AguaLPendingSliceHandoff.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaSchemaArrays AguaLArenaSlots AguaLArenaPool
  AguaLArenaPromotionList AguaLFrontIdGet AguaLPendingScratchPool AguaLPendingPoolLists
  AguaLPendingTempListFresh AguaLPendingTempHandles.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingTempListScratchIwReady.
Local Notation P := AguaCheckerSourceProgram.
Local Notation Span := AguaLPendingTempListScratchIwCopy.Span.

Local Notation quiet := AguaLPendingTempListAfterIw.quiet.
Local Opaque AguaCheckerSourceProgram W U abiFuelM.
Fixpoint Scope owner (k:nat) (c:stmt) (s:state) {struct c} : Prop := match c with
  | Seq a b => Scope owner k a s /\ forall t, step P (exec P k) a s = Ok (Normal,t) ->
      Scope owner k b t
  | Ite _ a b => Scope owner k a s /\ Scope owner k b s
  | While _ a => forall j u, Scope owner j a u
  | Call _ f es => f = "iw_pool" -> forall vs, evalArgs es s = Ok vs ->
      Span (heap s) (localsInit vs 0) (localsInit vs 2)
  | St64T _ _ _ e => owner = "iw_pool" -> forall v, evalE e s = Ok v -> Low v
  | _ => True
  end.
Lemma plain owner k c s : quiet owner c = true -> Scope owner k c s.
Proof.
  revert k s. induction c as
    [|x e|a j e|a j e|a IHa b IHb|test a IHa b IHb|test a IHa|
     |es|xs f args|e|g e|a tier j e|dest di src si n|dest di src si n|
     x src j e classes|a tier j e]; intros k s Safe;cbn [AguaLPendingTempListAfterIw.quiet] in Safe;cbn [Scope];try exact I.
  - apply andb_true_iff in Safe as [A0 B]. split;[exact (IHa _ _ A0)|intros;apply IHb;exact B].
  - apply andb_true_iff in Safe as [A0 B]. exact (conj (IHa _ _ A0) (IHb _ _ B)).
  - intros j u. exact (IHa _ _ Safe).
  - intro Eq;subst f;discriminate Safe.
  - intro Eq;subst owner;discriminate Safe.
Qed.

Local Opaque exec invoke run ld64 add sub X64Words.eqb set64 len64 bound.
Local Ltac reduce_body H :=
  cbn [step evalC evalCmp evalE evalArgs bind heap locals localsInit nth
       setHeap setLocs setLoc Nat.eqb hd tl negb] in H.
Local Ltac proceed t H := split;[apply plain;reflexivity|];intros t H.
Local Ltac next t H :=
  let Eq := fresh "Eq" in reduce_body H; injection H as Eq; subst t.
Lemma allocate k s t :
  Span (heap s) (locals s 0) (locals s 1) ->
  step P (exec P k) (Call [2%nat] "pool_room" [Var 1]) s = Ok (Normal,t) ->
  Span (heap t) (locals t 0) (locals t 1).
Proof.
  intros Source Run.
  destruct (AguaLPendingPinReadLevel.called _ _ _ _ _ _ Run)
    as (args & vs & mid & _ & Call & Last).
  subst t. change (Span (heap mid) (locals mid 0) (locals mid 1)).
  rewrite (@invoke_locals _ _ _ _ _ _ _ Call).
  exact (AguaLPendingTempListScratchIwCopy.alloc _ _ _ _ _ _ _ Call Source).
Qed.
Lemma lists k s :
  Span (heap s) (locals s 0) (locals s 1) ->
  Scope "intern_ls_iw" k (body AguaCheckerSourceFn0822) s.
Proof.
  intro Vector. cbn [body AguaCheckerSourceFn0822].
  split;[apply plain;reflexivity|]. intros t Run.
  split;[|intros;apply plain;reflexivity].
  intros _ vs Eval. cbn [evalArgs evalE bind] in Eval.
  injection Eval as Eq. subst vs. exact (allocate _ _ _ Vector Run).
Qed.
(** The first guard has to have selected the nonempty case in
    order for the store to be reached at all. *)
Lemma more k s tail :
  (X64Words.eqb (locals s 2) (W 0) = false -> Scope "iw_pool" k tail s) ->
  Scope "iw_pool" k
    (Seq (Ite (Compare AguaL.Eq (Var 2) (Const (W 0))) (Return [Const (W 0)]) Skip) tail) s.
Proof.
  intro Later. proceed t Run. cbn [step evalC evalCmp evalE bind] in Run.
  destruct (X64Words.eqb (locals s 2) (W 0)) eqn:Test;
    cbn [step evalArgs evalE bind] in Run;[discriminate Run|].
  injection Run as End. subst t. apply Later. first [exact Test | reflexivity].
Qed.

Local Lemma read_store k s t :
  step P (exec P k) (St64T 0 (Var 4) (Var 5) (Ld64 200 (Var 0))) s = Ok (Normal,t) ->
  exists v, ld64 (heap s) (tier0 200) (locals s 0) = Ok v /\
    t = setHeap s (set64 (heap s) (tierA 0 (locals s 4)) (locals s 5) v).
Proof.
  intro Write. cbn [step evalE bind] in Write.
  destruct (ld64 (heap s) (tier0 200) (locals s 0)) as [v|err] eqn:Read;
    cbn [bind] in Write; [|discriminate Write].
  destruct (bound (locals s 5) (words (heap s) (tierA 0 (locals s 4)))); [|discriminate Write].
  injection Write as Eq. exists v. split;[first [exact Read | reflexivity]|symmetry;exact Eq].
Qed.

Lemma recursive k s :
  Span (heap s) (locals s 0) (locals s 2) ->
  Scope "iw_pool" k (body AguaCheckerSourceFn0867) s.
Proof.
  intro Vector. cbn [body AguaCheckerSourceFn0867]. apply more. intro Nonempty.
  proceed a StepA. next a StepA. proceed b StepB. next b StepB.
  split.
  - intros _ v Read. change (ld64 (heap s) (tier0 200) (locals s 0) = Ok v) in Read.
    exact (proj1 (AguaLPendingTempListScratchIwCopy.source _ _ _ (locals s 1) _ Vector Nonempty Read)).
  - intros t Write. destruct (read_store _ _ _ Write) as (v & Read & End).
    subst t. change (ld64 (heap s) (tier0 200) (locals s 0) = Ok v) in Read.
    split;[|intros;apply plain;reflexivity].
    intros _ vs Eval. cbn [evalArgs evalE bind] in Eval. injection Eval as Eq. subst vs.
    exact (proj2 (AguaLPendingTempListScratchIwCopy.source _ _ _ (locals s 1) _ Vector Nonempty Read)).
Qed.

Section Root.
Variables input pins : list X64Words.byte.
Local Notation site := (Reach "check_a" abiFuelM [W 0] (loaded input pins)).
Definition At owner n c s :=
  match n with O => True | Datatypes.S k => Scope owner k c s end.
Lemma path owner n c s : site owner n c s -> At owner n c s.
Proof.
  intro Path. induction Path as
    [fd Lookup|owner k a b s Path IH|owner k a b s mid Path IH Prefix
    |owner k test a b s value Path IH Guard|owner k test a s Path IH Guard
    |owner k test a s mid Path IH Guard Body
    |owner k outputs f args s values fd Path IH Args Lookup].
  - destruct abiFuelM as [|k];[exact I|]. apply plain.
    destruct (proj1 (orb_true_iff _ _) (AguaLPendingTempListAfterIw.closed _ AguaLPendingTempListAfterIw.checked _ _ Lookup)) as [Bad|Clear].
    + discriminate Bad.
    + exact Clear.
  - exact (proj1 IH).
  - exact (proj2 IH mid Prefix).
  - destruct value;[exact (proj1 IH)|exact (proj2 IH)].
  - exact (IH k s).
  - destruct k;[exact I|exact IH].
  - destruct k as [|k];[exact I|].
    pose proof (AguaLPendingTempListAfterIw.closed _ AguaLPendingTempListAfterIw.checked _ _ Lookup) as Which.
    apply orb_true_iff in Which as [Special|Clear];[|exact (plain _ _ _ _ Clear)].
    unfold AguaLPendingTempListAfterIw.special in Special. apply orb_true_iff in Special as [Lists|Copy].
    + apply String.eqb_eq in Lists. subst f. rewrite AguaLPendingTempListAfterIw.entry_code in Lookup.
      injection Lookup as Eq. subst fd. apply lists.
      exact (AguaLPendingTempListScratchIwCopy.span _ _ _ (AguaLPendingTempListScratchIwArgs.arguments _ _ owner _ outputs args s values Path Args)).
    + apply String.eqb_eq in Copy. subst f. rewrite AguaLPendingTempListAfterIw.copy_code in Lookup.
      injection Lookup as Eq. subst fd. apply recursive.
      exact (IH eq_refl values Args).
Qed.

Theorem ready owner k outputs es s vs :
  site owner (Datatypes.S k) (Call outputs "iw_pool" es) s ->
  evalArgs es s = Ok vs -> Span (heap s) (localsInit vs 0) (localsInit vs 2).
Proof. intros Path Args. exact (path _ _ _ _ Path eq_refl vs Args). Qed.
Theorem narrow k a tier j e s v :
  site "iw_pool" (Datatypes.S k) (St64T a tier j e) s ->
  evalE e s = Ok v -> Low v.
Proof.
  intros Path Read. exact (path _ _ _ _ Path eq_refl v Read).
Qed.
End Root.
End AguaLPendingTempListScratchIwReady.
Print Assumptions AguaLPendingTempListScratchIwReady.ready AguaLPendingTempListScratchIwReady.narrow.
