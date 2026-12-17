(** The array-144 span also covers every reached spn_pool store.
    Each recursive call advances the source and consumes exactly
    one word. The result includes stores before a failing suffix. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaSchemaArrays AguaLArenaSlots AguaLArenaPool
  AguaLArenaPromotionList AguaLFrontIdGet AguaLPendingScratchPool
  AguaCheckerSourceProgram AguaLPendingPoolLists AguaCheckerSourcePart047
  AguaCheckerSourcePart048 AguaLPendingPersistentCode AguaLPendingWorkerPoolCursor
  AguaLPendingTempListPublish AguaLPendingTempListCopy AguaLPendingTempListFresh
  AguaLPendingTempHandles AguaLPendingLqPath
  AguaLPendingTempListAfterSpans.
Import AguaLPendingLqPath.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaSchemaArrays AguaLArenaSlots AguaLArenaPool
  AguaLArenaPromotionList AguaLFrontIdGet AguaLPendingScratchPool AguaLPendingPoolLists
  AguaLPendingTempListFresh AguaLPendingTempHandles.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingTempListAfterSpn.
Local Notation P := AguaCheckerSourceProgram.
Local Notation Span := AguaLPendingTempListCopy.Span.

(** Every call of spn_pool is either its own recursive tail or
    the copy just before spn_ls commits the new cursor. *)
Definition special owner :=
  String.eqb owner "spn_ls" || String.eqb owner "spn_pool".
Fixpoint quiet owner c := match c with
  | Seq a b | Ite _ a b => quiet owner a && quiet owner b
  | While _ a => quiet owner a
  | Call _ f _ => negb (String.eqb f "spn_pool")
  | St64T _ _ _ _ => negb (String.eqb owner "spn_pool")
  | _ => true
  end.
Definition check (p:program) := forallb (fun e => special (fst e) || quiet (fst e) (body (snd e))) p.
Lemma checked : check P = true.
Proof. vm_compute. reflexivity. Qed.
Lemma closed p : check p = true -> forall f fd, lookup p f = Some fd ->
  special f || quiet f (body fd) = true.
Proof.
  induction p as [|[key decl] rest IH];intros Program owner fd Lookup;[discriminate|].
  cbn [check forallb fst snd] in Program. apply andb_true_iff in Program as [Head Tail].
  cbn [lookup] in Lookup. destruct (String.eqb owner key) eqn:H.
  - apply String.eqb_eq in H. subst owner. injection Lookup as Same. subst fd. exact Head.
  - exact (IH Tail _ _ Lookup).
Qed.
Local Opaque AguaCheckerSourceProgram W U.
Fixpoint Scope owner (k:nat) (c:stmt) (s:state) {struct c} : Prop := match c with
  | Seq a b => Scope owner k a s /\ forall t, step P (exec P k) a s = Ok (Normal,t) ->
      Scope owner k b t
  | Ite _ a b => Scope owner k a s /\ Scope owner k b s
  | While _ a => forall j u, Scope owner j a u
  | Call _ f es => f = "spn_pool" -> forall vs, evalArgs es s = Ok vs ->
      Span (heap s) (localsInit vs 0) (localsInit vs 2)
  | St64T _ _ _ e => owner = "spn_pool" -> forall v, evalE e s = Ok v -> Low v
  | _ => True
  end.
Lemma plain owner k c s : quiet owner c = true -> Scope owner k c s.
Proof.
  revert k s. induction c as
    [|x e|a j e|a j e|a IHa b IHb|test a IHa b IHb|test a IHa|
     |es|xs f args|e|g e|a tier j e|dest di src si n|dest di src si n|
     x src j e classes|a tier j e]; intros k s Safe;cbn [quiet] in Safe;cbn [Scope];try exact I.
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
Local Ltac begin_read m H t :=
  reduce_body H;
  destruct (ld64 m (tier0 1) (W 0)) as [base|err] eqn:Read;
    reduce_body H; [|discriminate];
  let At := fresh "At" in
  pose proof (front_id_ld64 _ _ _ _ Read) as At; change (poolTop m = base) in At;
  subst base; next t H.

(** Extract each successful guard from its actual step before
    reducing expressions. Intermediate assignments can then be
    evaluated by conversion, independently of the syntax left by cbn. *)
Local Lemma pass owner k test tail s :
  (evalC test s = Ok false -> Scope owner k tail s) ->
  Scope owner k (Seq (Ite test (Stop (Const (W 0))) Skip) tail) s.
Proof.
  intro Later. proceed t Run. cbn [step] in Run.
  destruct (evalC test s) as [[|]|err] eqn:Test; cbn [step evalE bind] in Run;
    [discriminate Run| |discriminate Run].
  injection Run as End. subst t. apply Later. first [exact Test | reflexivity].
Qed.

Lemma lists k s :
  Span (heap s) (locals s 0) (locals s 1) ->
  Scope "spn_ls" k (body AguaCheckerSourceFn1531) s.
Proof.
  intro Vector. cbn [body AguaCheckerSourceFn1531].
  proceed a StepA. begin_read (heap s) StepA a.
  proceed b StepB. next b StepB. proceed c StepC. next c StepC.
  apply pass. intros _. apply pass. intros _.
  split;[|intros;apply plain;reflexivity].
  intros _ vs Eval. cbn [evalArgs evalE bind] in Eval.
  injection Eval as Eq. subst vs. exact Vector.
Qed.

(** The first guard has to have selected the nonempty case in
    order for the store to be reached at all. *)
Lemma more k s tail :
  (X64Words.eqb (locals s 2) (W 0) = false -> Scope "spn_pool" k tail s) ->
  Scope "spn_pool" k
    (Seq (Ite (Compare AguaL.Eq (Var 2) (Const (W 0))) (Return [Const (W 0)]) Skip) tail) s.
Proof.
  intro Later. proceed t Run. cbn [step evalC evalCmp evalE bind] in Run.
  destruct (X64Words.eqb (locals s 2) (W 0)) eqn:Test;
    cbn [step evalArgs evalE bind] in Run;[discriminate Run|].
  injection Run as End. subst t. apply Later. first [exact Test | reflexivity].
Qed.

Local Lemma read_store k s t :
  step P (exec P k) (St64T 0 (Var 4) (Var 5) (Ld64 144 (Var 0))) s = Ok (Normal,t) ->
  exists v, ld64 (heap s) (tier0 144) (locals s 0) = Ok v /\
    t = setHeap s (set64 (heap s) (tierA 0 (locals s 4)) (locals s 5) v).
Proof.
  intro Write. cbn [step evalE bind] in Write.
  destruct (ld64 (heap s) (tier0 144) (locals s 0)) as [v|err] eqn:Read;
    cbn [bind] in Write; [|discriminate Write].
  destruct (bound (locals s 5) (words (heap s) (tierA 0 (locals s 4)))); [|discriminate Write].
  injection Write as Eq. exists v. split;[first [exact Read | reflexivity]|symmetry;exact Eq].
Qed.

Lemma recursive k s :
  Span (heap s) (locals s 0) (locals s 2) ->
  Scope "spn_pool" k (body AguaCheckerSourceFn1532) s.
Proof.
  intro Vector. cbn [body AguaCheckerSourceFn1532]. apply more. intro Nonempty.
  proceed a StepA. next a StepA. proceed b StepB. next b StepB.
  split.
  - intros _ v Read. change (ld64 (heap s) (tier0 144) (locals s 0) = Ok v) in Read.
    exact (proj1 (AguaLPendingTempListCopy.source _ _ _ (locals s 1) _ Vector Nonempty Read)).
  - intros t Write. destruct (read_store _ _ _ Write) as (v & Read & End).
    subst t. change (ld64 (heap s) (tier0 144) (locals s 0) = Ok v) in Read.
    split;[|intros;apply plain;reflexivity].
    intros _ vs Eval. cbn [evalArgs evalE bind] in Eval. injection Eval as Eq. subst vs.
    exact (proj2 (AguaLPendingTempListCopy.source _ _ _ (locals s 1) _ Vector Nonempty Read)).
Qed.

Section Root.
Variable fuel : nat.
Variable initial : mem.
Local Notation site := (Reach "check_a" fuel [W 0] initial).
Definition At owner n c s :=
  match n with O => True | Datatypes.S k => Scope owner k c s end.
Lemma path owner n c s : site owner n c s -> At owner n c s.
Proof.
  intro Path. induction Path as
    [fd Lookup|owner k a b s Path IH|owner k a b s mid Path IH Prefix
    |owner k test a b s value Path IH Guard|owner k test a s Path IH Guard
    |owner k test a s mid Path IH Guard Body
    |owner k outputs f args s values fd Path IH Args Lookup].
  - destruct fuel as [|k];[exact I|]. apply plain.
    destruct (proj1 (orb_true_iff _ _) (closed _ checked _ _ Lookup)) as [Bad|Clear].
    + discriminate Bad.
    + exact Clear.
  - exact (proj1 IH).
  - exact (proj2 IH mid Prefix).
  - destruct value;[exact (proj1 IH)|exact (proj2 IH)].
  - exact (IH k s).
  - destruct k;[exact I|exact IH].
  - destruct k as [|k];[exact I|].
    pose proof (closed _ checked _ _ Lookup) as Which.
    apply orb_true_iff in Which as [Special|Clear];[|exact (plain _ _ _ _ Clear)].
    unfold special in Special. apply orb_true_iff in Special as [Lists|Copy].
    + apply String.eqb_eq in Lists. subst f. rewrite lists_code in Lookup.
      injection Lookup as Eq. subst fd. apply lists.
      exact (AguaLPendingTempListAfterSpans.span fuel initial owner _ outputs args s values Path Args).
    + apply String.eqb_eq in Copy. subst f. rewrite copy_code in Lookup.
      injection Lookup as Eq. subst fd. apply recursive.
      exact (IH eq_refl values Args).
Qed.

Theorem narrow k a tier j e s v :
  site "spn_pool" (Datatypes.S k) (St64T a tier j e) s ->
  evalE e s = Ok v -> Low v.
Proof.
  intros Path Read. exact (path _ _ _ _ Path eq_refl v Read).
Qed.
End Root.
End AguaLPendingTempListAfterSpn.
Print Assumptions AguaLPendingTempListAfterSpn.checked
  AguaLPendingTempListAfterSpn.narrow.
