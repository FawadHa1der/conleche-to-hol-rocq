(** All actual pl_put arguments come from the pl_arm result.
    The second pl_find keeps the result register unchanged. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLPendingLqPath AguaLPendingSliceTrace AguaLPendingTempHandles
  AguaLPendingPinReadLevel AguaLPendingExprRows AguaLPendingMissScope
  AguaLPendingTempListPiStore AguaLPendingTempListPiWrapper
  AguaLArenaMemory AguaLArenaPool AguaLArenaPromotionList AguaLFrontIdGet
  AguaCheckerSourceProgram AguaCheckerSourcePart040 AguaCheckerSourcePart041 AguaCheckerSourcePart042.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLPendingLqPath AguaLPendingSliceTrace AguaLPendingTempHandles
  AguaLPendingTempListPiStore AguaLArenaMemory AguaLArenaPool AguaLArenaPromotionList AguaLFrontIdGet.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
From ConLeche Require Import AguaLPendingTempListPiArm.
Module AguaLPendingTempListPiArgs.
Local Notation P := AguaCheckerSourceProgram.
Module D := AguaLPendingPinReadLevel.
Module E := AguaLPendingExprRows.
Module A := AguaLPendingTempListPiArm.
Lemma code : lookup P "promote_l" = Some AguaCheckerSourceFn1343.
Proof. reflexivity. Qed.
Definition special owner := String.eqb owner "promote_l".
Fixpoint quiet c := match c with
  | Seq a b | Ite _ a b => quiet a && quiet b
  | While _ a => quiet a
  | Call _ f _ => negb (String.eqb f "pl_put")
  | _ => true
  end.
Definition check (p:program) := forallb (fun e => special (fst e) || quiet (body (snd e))) p.
Lemma checked : check P = true.
Proof. vm_compute. reflexivity. Qed.
Lemma closed p : check p = true -> forall f fd, lookup p f = Some fd ->
  special f || quiet (body fd) = true.
Proof.
  induction p as [|[key decl] rest IH];intros Program owner fd Lookup;[discriminate|].
  cbn [check forallb fst snd] in Program. apply andb_true_iff in Program as [Head Tail].
  cbn [lookup] in Lookup. destruct (String.eqb owner key) eqn:H.
  - apply String.eqb_eq in H. subst owner. injection Lookup as Same. subst fd. exact Head.
  - exact (IH Tail _ _ Lookup).
Qed.
Local Opaque AguaCheckerSourceProgram W U exec invoke.
Section Loaded.
Variable fuel : nat.
Variable initial : mem.
Local Notation At := (site fuel initial).
Hypothesis Tables : A.Tables fuel initial.
Fixpoint Scope owner k c s {struct c} : Prop := match c with
  | Seq a b => Scope owner k a s /\ forall t,
      step P (exec P k) a s = Ok (Normal,t) ->
      At owner (Datatypes.S k) a s -> Scope owner k b t
  | Ite _ a b => Scope owner k a s /\ Scope owner k b s
  | While _ a => forall j u, Scope owner j a u
  | Call _ f es => f = "pl_put" -> forall vs, evalArgs es s = Ok vs -> Low (localsInit vs 2)
  | _ => True
  end.
Lemma plain owner k c s : quiet c = true -> Scope owner k c s.
Proof.
  revert k s. induction c as
    [|x e|a j e|a j e|a IHa b IHb|test a IHa b IHb|test a IHa|
     |es|xs f args|e|g e|a tier j e|dest di src si n|dest di src si n|
     x src j e classes|a tier j e]; intros k s Safe;cbn [quiet] in Safe;cbn [Scope];
     try exact I.
  - apply andb_true_iff in Safe as [A B]. split;[exact (IHa _ _ A)|intros;apply IHb;exact B].
  - apply andb_true_iff in Safe as [A B]. exact (conj (IHa _ _ A) (IHb _ _ B)).
  - intros j u. exact (IHa _ _ Safe).
  - intro Eq. subst f. discriminate Safe.
Qed.
Lemma arm k args s u :
  At "promote_l" (Datatypes.S k) (Call [5%nat] "pl_arm" args) s ->
  step P (exec P k) (Call [5%nat] "pl_arm" args) s = Ok (Normal,u) ->
  Low (locals u 5).
Proof.
  intros Path Run. destruct (D.called _ _ _ _ _ _ Run)
    as (xs & vs & t & Args & Call & Last). subst u.
  exact (A.result _ _ Tables _ _ _ _ _ _ _ Path Args Call).
Qed.
Lemma keep k name args s t :
  step P (exec P k) (Call [2%nat;3%nat;4%nat] name args) s = Ok (Normal,t) ->
  locals t 5 = locals s 5.
Proof.
  intro Run. destruct (D.called _ _ _ _ _ _ Run)
    as (xs & vs & u & Args & Call & Last). subst t.
  change (locals u 5 = locals s 5). now rewrite (@invoke_locals _ _ _ _ _ _ _ Call).
Qed.
Lemma keep_put k args s t :
  step P (exec P k) (Call [6%nat] "pl_put" args) s = Ok (Normal,t) ->
  locals t 5 = locals s 5.
Proof.
  intro Run. destruct (D.called _ _ _ _ _ _ Run)
    as (xs & vs & u & Args & Call & Last). subst t.
  change (locals u 5 = locals s 5). now rewrite (@invoke_locals _ _ _ _ _ _ _ Call).
Qed.
Lemma body_scope k s : Scope "promote_l" k (body AguaCheckerSourceFn1343) s.
Proof.
  cbn [body AguaCheckerSourceFn1343].
  do 4 (split;[apply plain;reflexivity|];intros ? _ _).
  split;[apply plain;reflexivity|]. intros u Run Path.
  split;[apply plain;reflexivity|]. intros t Find _.
  split;[|intros;exact I]. intros _ vs Eval.
  cbn [evalArgs evalE bind] in Eval. injection Eval as Eq. subst vs.
  change (Low (locals t 5)). rewrite (keep _ _ _ _ _ Find).
  exact (arm _ _ _ _ Path Run).
Qed.
Theorem path owner n c s : At owner n c s ->
  match n with O => True | Datatypes.S k => Scope owner k c s end.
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
  - exact (proj2 IH mid Prefix (@First _ _ _ _ _ _ _ _ _ Path)).
  - destruct value;[exact (proj1 IH)|exact (proj2 IH)].
  - exact (IH k s).
  - destruct k;[exact I|exact IH].
  - destruct k as [|k];[exact I|].
    pose proof (closed _ checked _ _ Lookup) as Which.
    apply orb_true_iff in Which as [Special|Clear];[|exact (plain _ _ _ _ Clear)].
    unfold special in Special. apply String.eqb_eq in Special. subst f. rewrite code in Lookup.
    injection Lookup as Eq. subst fd. exact (body_scope _ _).
Qed.
End Loaded.
End AguaLPendingTempListPiArgs.
Print Assumptions AguaLPendingTempListPiArgs.checked
  AguaLPendingTempListPiArgs.path.
