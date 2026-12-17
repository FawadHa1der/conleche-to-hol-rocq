(** Static classification of the two non-recursive lv_intern call sites.
    All premises concern the earlier input reads of substitution or the
    lookup vector. No condition is imposed on a returned temporary. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLPendingLqPath AguaLPendingPinReadLevel AguaLPendingParamOrigins
  AguaLPendingTempHandles AguaLPendingTempReads AguaLPendingTempLookup
  AguaLPendingTempSubCalls AguaLPendingTempSub AguaLPendingTempRoute
  AguaCheckerSourcePart031 AguaCheckerSourcePart047 AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLPendingLqPath AguaLPendingTempHandles.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingTempSites.
Module D := AguaLPendingPinReadLevel.
Module V := AguaLPendingTempLookup.
Module R := AguaLPendingTempReads.
Module H := AguaLPendingTempRoute.
Module O := AguaLPendingParamOrigins.
Local Notation P := AguaCheckerSourceProgram.

Definition subcall := Call [5%nat] "lp_substl" [Var 0;Var 1;Var 2;Var 3;Var 4].
Definition look := Call [7%nat;8%nat] "lp_lookup" [Var 3;Var 4;Var 5;Var 6;Ld64 136 (Var 0)].
Definition special f :=
  String.eqb f "lv_intern" || String.eqb f "slp_go" || String.eqb f "lv_sub_int".
Fixpoint quiet c := match c with
  | Seq a b | Ite _ a b => quiet a && quiet b
  | While _ a => quiet a
  | Call _ f _ => negb (String.eqb f "lv_intern")
  | _ => true
  end.
Definition policy (p:program) :=
  forallb (fun e => special (fst e) || quiet (body (snd e))) p.
Lemma checked : policy P = true.
Proof. vm_compute. reflexivity. Qed.
Lemma closed p : policy p = true -> forall o fd, lookup p o = Some fd ->
  special o = false -> quiet (body fd) = true.
Proof.
  induction p as [|[f d] rest IH];intros All o fd At Other;[discriminate|].
  cbn [policy forallb fst snd] in All. apply andb_true_iff in All as [Head Tail].
  cbn [lookup] in At. destruct (String.eqb o f) eqn:E.
  - apply String.eqb_eq in E. subst o. injection At as Same. subst fd.
    rewrite Other in Head. exact Head.
  - exact (IH Tail _ _ At Other).
Qed.
Lemma sub_code : lookup P "lv_sub_int" = Some AguaCheckerSourceFn0992.
Proof. reflexivity. Qed.
Lemma slp_code : lookup P "slp_go" = Some AguaCheckerSourceFn1523.
Proof. reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram W U exec invoke ld64.
Section Root.
Variable root:string.
Variable fuel:nat.
Variable actual:list word.
Variable initial:mem.
Local Notation site := (Reach root fuel actual initial).

Definition SubInputs := forall k s,
  site "lv_sub_int" (Datatypes.S k) subcall s ->
  Low (locals s 0) /\ R.Succ (heap s) /\ V.Span (heap s) (locals s 3) (locals s 4).
Definition LookupInputs := forall k s,
  site "slp_go" (Datatypes.S k) look s ->
  V.Span (heap s) (locals s 5) (locals s 6).

Fixpoint Scope owner (k:nat) (c:stmt) (s:state) {struct c} : Prop := match c with
  | Seq a b => Scope owner k a s /\ forall t,
      site owner (Datatypes.S k) a s -> step P (exec P k) a s = Ok (Normal,t) ->
      Scope owner k b t
  | Ite _ a b => Scope owner k a s /\ Scope owner k b s
  | While _ a => forall j u, Scope owner j a u
  | Call _ f es => f = "lv_intern" ->
      forall vs, evalArgs es s = Ok vs -> Handle (heap s) (localsInit vs 0)
  | _ => True
  end.
Lemma plain owner k c s : quiet c = true -> Scope owner k c s.
Proof.
  revert k s. induction c as
    [|x e|a j e|a j e|a IHa b IHb|test a IHa b IHb|test a IHa|
     |es|xs f args|e|g e|a tier j e|dest di src si n|dest di src si n|
     x src j e classes|a tier j e]; intros k s Safe; cbn [quiet] in Safe; cbn [Scope];try exact I.
  - apply andb_true_iff in Safe as [A B].
    split;[exact (IHa k s A)|intros t _ _;exact (IHb k t B)].
  - apply andb_true_iff in Safe as [A B]. exact (conj (IHa k s A) (IHb k s B)).
  - intros j u. exact (IHa _ _ Safe).
  - intro Eq. subst f. discriminate.
Qed.
Hypothesis Sub : SubInputs.
Hypothesis Lookup : LookupInputs.
Lemma subsite k s :
  Scope "lv_sub_int" k (body AguaCheckerSourceFn0992) s.
Proof.
  cbn [body AguaCheckerSourceFn0992].
  split;[exact I|]. intros u _ _.
  split;[apply plain;reflexivity|]. intros mid Path Run.
  destruct (Sub _ _ Path) as (Small0 & Width & Vector).
  destruct (D.called _ _ _ _ _ _ Run) as (xs & vs & v & Args & Call & Last).
  cbn [evalArgs evalE bind] in Args. injection Args as Eq. subst xs mid.
  destruct (AguaLPendingTempSub.sub k [locals u 0;locals u 1;locals u 2;locals u 3;locals u 4]
    u vs v Width Vector (Small _ _ Small0) Call) as [_ Tree].
  split;[|intros;exact I]. intros _ input Eval.
  change (Ok [hd (W 0) vs] = Ok input) in Eval. injection Eval as Eq. subst input. exact Tree.
Qed.
Lemma slpsite k s :
  Scope "slp_go" k (body AguaCheckerSourceFn1523) s.
Proof.
  cbn [body AguaCheckerSourceFn1523].
  split;[apply plain;reflexivity|]. intros u _ _.
  split;[apply plain;reflexivity|]. intros mid Path Run.
  pose proof (Lookup _ _ Path) as Vector.
  destruct (D.called _ _ _ _ _ _ Run) as (xs & vs & v & Args & Call & Last).
  cbn [evalArgs evalE bind] in Args.
  destruct (ld64 (heap u) (tier0 136) (locals u 0)) as [n|err];
    cbn [bind] in Args;[|discriminate].
  injection Args as Eq. subst xs mid.
  destruct (V.call k [locals u 3;locals u 4;locals u 5;locals u 6;n]
    u vs v Vector Call) as [_ Narrow].
  split;[|intros;apply plain;reflexivity].
  split;[|apply plain;reflexivity]. intros _ input Eval.
  change (Ok [hd (W 0) (tl vs)] = Ok input) in Eval. injection Eval as Eq. subst input.
  exact (Small _ _ Narrow).
Qed.
Definition At owner n c s := owner <> "lv_intern" ->
  match n with O => True | Datatypes.S k => Scope owner k c s end.
Lemma enter f n fd s : lookup P f = Some fd -> At f n (body fd) s.
Proof.
  intros Find Other. destruct n as [|k];[exact I|].
  destruct (special f) eqn:Check.
  2:{ exact (plain _ _ _ _ (closed _ checked _ _ Find Check)). }
  unfold special in Check. apply orb_true_iff in Check as [Both|Level].
  - apply orb_true_iff in Both as [Self|Slp].
    + apply String.eqb_eq in Self. contradiction.
    + apply String.eqb_eq in Slp. subst f. rewrite slp_code in Find.
      injection Find as Eq. subst fd. exact (slpsite _ _).
  - apply String.eqb_eq in Level. subst f. rewrite sub_code in Find.
    injection Find as Eq. subst fd. exact (subsite _ _).
Qed.
Lemma path owner n c s : site owner n c s -> At owner n c s.
Proof.
  intro Path. induction Path as
    [fd Find|owner k a b s Path IH|owner k a b s mid Path IH Prefix
    |owner k test a b s value Path IH Guard|owner k test a s Path IH Guard
    |owner k test a s mid Path IH Guard Body
    |owner k outputs f args s values fd Path IH Args Find].
  - exact (enter _ _ _ _ Find).
  - intro Other. exact (proj1 (IH Other)).
  - intro Other. exact (proj2 (IH Other) mid (@First _ _ _ _ _ _ _ _ _ Path) Prefix).
  - intro Other. destruct value;[exact (proj1 (IH Other))|exact (proj2 (IH Other))].
  - intro Other. exact (IH Other k s).
  - intro Other. destruct k as [|k];[exact I|exact (IH Other)].
  - exact (enter _ _ _ _ Find).
Qed.
Lemma seeds : H.Seeds root fuel actual initial.
Proof.
  intros owner k xs es s vs Path Other Args.
  exact (path _ _ _ _ Path Other eq_refl _ Args).
Qed.
Theorem raw :
  root <> "lv_intern" -> H.Width root fuel actual initial -> O.Raw root fuel actual initial.
Proof.
  intros Outer Width. exact (H.raw root fuel actual initial Outer seeds Width).
Qed.
End Root.
End AguaLPendingTempSites.
Print Assumptions AguaLPendingTempSites.raw.
