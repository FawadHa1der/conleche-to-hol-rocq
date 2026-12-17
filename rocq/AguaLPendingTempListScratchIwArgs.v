(** The only two callers of intern_ls_iw use param_levels_go
    and a singleton from eq_at1 respectively. No width condition
    is needed on other entries of the IW workspace. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads
  AguaLAbiLayout AguaLArenaMemory AguaLArenaPool AguaLPendingPoolLists
  AguaLPendingLqPath AguaLPendingSliceHandoff AguaLPendingTempListAfterReserve
  AguaCheckerSourceProgram AguaCheckerSourcePart014 AguaCheckerSourcePart038
  AguaLPendingTempListPiPrefix AguaLPendingTempListPiStore AguaLPendingTempSuccBounds
  AguaLPendingPinReadLevel AguaLPendingTempHandles AguaLPendingTempListScratchIwParam AguaLPendingTempListScratchIwVector.
Import AguaLPendingTempListScratchIwVector AguaLPendingTempHandles.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads
  AguaLAbiLayout AguaLArenaMemory AguaLArenaPool AguaLPendingPoolLists
  AguaLPendingLqPath AguaLPendingSliceHandoff AguaLPendingTempListAfterReserve.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingTempListScratchIwArgs.
Local Notation P := AguaCheckerSourceProgram.
Lemma params_code : lookup P "param_levels" = Some AguaCheckerSourceFn1233.
Proof. reflexivity. Qed.
Lemma eq_code : lookup P "eq_at1" = Some AguaCheckerSourceFn0459.
Proof. reflexivity. Qed.
Definition special owner :=
  String.eqb owner "param_levels" || String.eqb owner "eq_at1".
Fixpoint quiet (owner : string) c := match c with
  | Seq a b | Ite _ a b => quiet owner a && quiet owner b
  | While _ a => quiet owner a
  | Call _ f _ => negb (String.eqb f "intern_ls_iw")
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
Local Opaque AguaCheckerSourceProgram W U abiFuelM.
Section Actual.
Variables input pins : list X64Words.byte.
Local Notation site := (Reach "check_a" abiFuelM [W 0] (loaded input pins)).
Fixpoint Scope owner (k:nat) (c:stmt) (s:state) {struct c} : Prop := match c with
  | Seq a b => Scope owner k a s /\ forall t, step P (exec P k) a s = Ok (Normal,t) ->
      site owner (Datatypes.S k) a s ->
      Scope owner k b t
  | Ite _ a b => Scope owner k a s /\ Scope owner k b s
  | While _ a => forall j u, Scope owner j a u
  | Call _ f es => f = "intern_ls_iw" -> forall vs, evalArgs es s = Ok vs ->
      Vector (heap s) (localsInit vs 0) (localsInit vs 1)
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
Qed.


Local Opaque invoke exec run.
Lemma params k s : Scope "param_levels" k (body AguaCheckerSourceFn1233) s.
Proof.
  cbn [body AguaCheckerSourceFn1233].
  split;[apply plain;reflexivity|]. intros mid Run _.
  destruct (AguaLPendingPinReadLevel.called _ _ _ _ _ _ Run) as (xs & vs & u & _ & Call & Last).
  subst mid. split;[|intros;apply plain;reflexivity].
  intros _ values Args. cbn [evalArgs evalE bind] in Args. injection Args as Eq. subst values.
  exact (AguaLPendingTempListScratchIwParam.vector _ _ _ _ _ Call).
Qed.
Lemma eq_one k s : Scope "eq_at1" k (body AguaCheckerSourceFn0459) s.
Proof.
  cbn [body AguaCheckerSourceFn0459].
  split;[apply plain;reflexivity|]. intros a _ _.
  split;[apply plain;reflexivity|]. intros b Run Path.
  destruct (AguaLPendingPinReadLevel.called _ _ _ _ _ _ Run) as (xs & vs & u & Args & Call & Last).
  change (Ok [locals a 3] = Ok xs) in Args. injection Args as Eq. subst xs.
  assert (Width : Low (locals b 4)).
  { subst b. exact (AguaLPendingTempSuccBounds.low _ _ _ _ _
      (AguaLPendingTempListPiPrefix.reached input pins abiFuelM _ _ _ _ Path eq_refl
        AguaLPendingTempListPiStore.Succ) Call). }
  split;[apply plain;reflexivity|]. intros c Next _.
  destruct (AguaLPendingPinReadLevel.called _ _ _ _ _ _ Next)
    as (ys & ws & v & Eval & New & Done).
  change (Ok [locals b 4] = Ok ys) in Eval. injection Eval as Eq. subst ys c.
  split;[|intros;apply plain;reflexivity].
  intros _ values E. cbn [evalArgs evalE bind] in E. injection E as Same. subst values.
  exact (AguaLPendingTempListScratchIwVector.singleton _ _ _ _ _ (AguaLPendingTempListScratchIwParam.as_run _ _ _ _ _ _ New) Width).
Qed.
Definition At owner n c s :=
  match n with O => True | Datatypes.S k => Scope owner k c s end.
Lemma path owner n c s : site owner n c s -> At owner n c s.
Proof.
  intro Path. induction Path as
    [fd Lookup|owner k a b s Path IH|owner k a b s mid Path IH Prefix
    |owner k test a b s value Path IH Guard|owner k test a s Path IH Guard
    |owner k test a s mid Path IH Guard Body
    |owner k outputs f args s values fd Path IH Args Lookup].
  - assert (Quiet : quiet "check_a" (body fd) = true).
    { pose proof (closed _ checked _ _ Lookup) as Good.
      apply orb_true_iff in Good as [Bad|Clear]; [discriminate Bad|exact Clear]. }
    destruct abiFuelM;[exact I|exact (plain _ _ _ _ Quiet)].
  - exact (proj1 IH).
  - exact (proj2 IH mid Prefix (@First _ _ _ _ _ _ _ _ _ Path)).
  - destruct value;[exact (proj1 IH)|exact (proj2 IH)].
  - exact (IH k s).
  - destruct k;[exact I|exact IH].
  - destruct k as [|k];[exact I|].
    pose proof (closed _ checked _ _ Lookup) as Which.
    apply orb_true_iff in Which as [Special|Clear];[|exact (plain _ _ _ _ Clear)].
    unfold special in Special. apply orb_true_iff in Special as [Lists|Copy].
    + apply String.eqb_eq in Lists. subst f. rewrite params_code in Lookup.
      injection Lookup as Eq. subst fd. exact (params _ _).
    + apply String.eqb_eq in Copy. subst f. rewrite eq_code in Lookup.
      injection Lookup as Eq. subst fd. exact (eq_one _ _).
Qed.

Theorem arguments owner k outputs args s values :
  site owner (Datatypes.S k) (Call outputs "intern_ls_iw" args) s ->
  evalArgs args s = Ok values -> Vector (heap s) (localsInit values 0) (localsInit values 1).
Proof. intros Path Args. exact (path _ _ _ _ Path eq_refl values Args). Qed.
End Actual.
End AguaLPendingTempListScratchIwArgs.
Print Assumptions AguaLPendingTempListScratchIwArgs.arguments.
