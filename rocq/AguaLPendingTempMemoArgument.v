(** A successful prefix of sl_memo reaching ilpl_put has already
    passed the explicit 32-bit guard. This argument depends on neither
    the result of lv_sub_int nor a denotation invariant. Adapted from
    AguaLPendingMemoSortArgument and AguaLPendingMemoSortValues. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads
  AguaLPendingPinReadLevel AguaLPendingLqPath AguaLPendingMemoSortHits
  AguaLPendingMemoSortArgument AguaLPendingMemoSortProgram AguaLPendingTempHandles
  AguaLPendingTempIntern AguaCheckerSourceProgram AguaCheckerSourcePart047.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads
  AguaLPendingLqPath AguaLPendingTempHandles.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingTempMemoArgument.
Local Notation P := AguaCheckerSourceProgram.
Module H := AguaLPendingMemoSortHits.
Module A := AguaLPendingMemoSortArgument.
Local Opaque AguaCheckerSourceProgram W U run exec invoke ld64.
Definition Input f es s := f = "ilpl_put" ->
  forall vs, evalArgs es s = Ok vs -> Low (localsInit vs 2).
Lemma checked k s u :
  step P (exec P k) A.guard s = Ok (Normal,u) -> Low (locals u 8).
Proof.
  intro Run.
  destruct (AguaLPendingMemoSortProgram.guard _ _ _ _ _ Run) as [Passed Eq].
  change (Ok (U (W 4294967296) <=? U (locals s 8)) = Ok false) in Passed.
  injection Passed as Width. rewrite AguaLPendingTempIntern.limit in Width.
  rewrite Eq. exact (proj1 (Z.leb_gt _ _) Width).
Qed.
Lemma again k s u :
  Low (locals s 8) -> step P (exec P k) H.find s = Ok (Normal,u) -> Low (locals u 8).
Proof.
  intros Fit Call. unfold H.find in Call.
  destruct (AguaLPendingPinReadLevel.called _ _ _ _ _ _ Call)
    as (xs & vs & t & Args & Run & Last).
  rewrite Last. change (Low (locals t 8)). rewrite (@invoke_locals _ _ _ _ _ _ _ Run).
  exact Fit.
Qed.
Lemma stored s : Low (locals s 8) -> Input "ilpl_put" A.args s.
Proof.
  intros Read _ vs Eval. cbn [A.args evalArgs evalE bind] in Eval.
  injection Eval as Eq. subst vs. exact Read.
Qed.
Fixpoint Scope (k:nat) (c:stmt) (s:state) {struct c} : Prop := match c with
  | Seq a b => Scope k a s /\ forall t, step P (exec P k) a s = Ok (Normal,t) ->
      Scope k b t
  | Ite test a b => forall flag, evalC test s = Ok flag ->
      if flag then Scope k a s else Scope k b s
  | While _ a => forall j u, Scope j a u
  | Call _ f es => Input f es s
  | _ => True
  end.
Lemma enter k s : Scope k (body AguaCheckerSourceFn1515) s.
Proof.
  cbn [body AguaCheckerSourceFn1515].
  split;[intros Eq;discriminate|]. intros a _. split;[intros [|] _;exact I|].
  intros b _. split;[intros Eq;discriminate|]. intros c _.
  split;[intros [|] _;exact I|]. intros d Guard.
  split;[intros Eq;discriminate|]. intros e Lookup.
  split;[exact (stored e (again k d e (checked k c d Guard) Lookup))|].
  intros;exact I.
Qed.
Lemma free k c s : A.quiet c = true -> Scope k c s.
Proof.
  revert k s. induction c as
    [|x e|a j e|a j e|a IHa b IHb|test a IHa b IHb|test a IHa|
     |es|xs f args|e|g e|a tier j e|dest di src si n|dest di src si n|
     x src j e classes|a tier j e];
    intros k s Quiet;cbn [Scope];try exact I.
  - apply andb_true_iff in Quiet as [Left Right].
    split;[exact (IHa k s Left)|intros;apply IHb;exact Right].
  - apply andb_true_iff in Quiet as [Left Right].
    intros [|] _;[exact (IHa k s Left)|exact (IHb k s Right)].
  - intros j u. exact (IHa j u Quiet).
  - intros Eq. subst f. discriminate Quiet.
Qed.
Definition At n c s := match n with O => True | Datatypes.S k => Scope k c s end.
Lemma fresh f n fd s : lookup P f = Some fd -> At n (body fd) s.
Proof.
  intro Lookup. destruct n as [|k];[exact I|].
  pose proof (A.closed _ A.verified _ _ Lookup) as Check. apply orb_true_iff in Check as [Owner|Quiet].
  - apply String.eqb_eq in Owner. subst f. rewrite H.code in Lookup. injection Lookup as Eq.
    subst fd. exact (enter _ _).
  - exact (free _ _ _ Quiet).
Qed.
Section Worker.
Variable root : string.
Variable fuel : nat.
Variable actual : list word.
Variable initial : mem.
Local Notation route := (Reach root fuel actual initial).
Lemma path owner n c s : route owner n c s -> At n c s.
Proof.
  intro Path. induction Path as
    [fd Lookup|owner k a b s Path IH|owner k a b s mid Path IH Prefix
    |owner k guard a b s value Path IH Guard|owner k guard a s Path IH Guard
    |owner k guard a s mid Path IH Guard Body
    |owner k outputs f es s values fd Path IH Args Lookup].
  - exact (fresh _ _ _ _ Lookup).
  - exact (proj1 IH).
  - exact (proj2 IH mid Prefix).
  - pose proof (IH value Guard) as Branch. destruct value;exact Branch.
  - exact (IH k s).
  - destruct k;[exact I|]. exact IH.
  - exact (fresh _ _ _ _ Lookup).
Qed.
Theorem value owner k outputs es s vs :
  route owner (Datatypes.S k) (Call outputs "ilpl_put" es) s ->
  evalArgs es s = Ok vs -> Low (localsInit vs 2).
Proof.
  intros Path Args. exact (path _ _ _ _ Path eq_refl vs Args).
Qed.
End Worker.
End AguaLPendingTempMemoArgument.
Print Assumptions AguaLPendingTempMemoArgument.value.
