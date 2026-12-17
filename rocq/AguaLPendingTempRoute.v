(** A successful recursive interning argument inherits its provenance
    from the corresponding child of lv_node. This proof also covers
    prefixes that never return and never reach a successful final state. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLPendingPinReadLevel AguaLPendingWorkerLevelRead AguaLPendingLqPath
  AguaLPendingMissScope AguaLPendingParamOrigins AguaLPendingTempHandles
  AguaLPendingTempReads AguaCheckerSourcePart030 AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLPendingLqPath AguaLPendingTempHandles.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingTempRoute.
Local Notation P := AguaCheckerSourceProgram.
Module O := AguaLPendingParamOrigins.
Module L := AguaLPendingWorkerLevelRead.
Module R := AguaLPendingTempReads.
Module M := AguaLPendingMissScope.
Module D := AguaLPendingPinReadLevel.
Local Opaque AguaCheckerSourceProgram W U exec invoke X64Words.eqb.
Definition Seeds root fuel actual initial :=
  forall owner k xs es s vs,
    Reach root fuel actual initial owner (Datatypes.S k) (Call xs "lv_intern" es) s ->
    owner <> "lv_intern" -> evalArgs es s = Ok vs ->
    Handle (heap s) (localsInit vs 0).
Definition Width root fuel actual initial :=
  forall k s, Reach root fuel actual initial "lv_intern" (Datatypes.S k) O.node s ->
    R.Succ (heap s).

Fixpoint quiet c := match c with
  | Seq a b | Ite _ a b => quiet a && quiet b
  | While _ a => quiet a
  | Call _ f _ => negb (String.eqb f "lv_node" || String.eqb f "lv_intern")
  | _ => true
  end.
Fixpoint Scope (k:nat) (c:stmt) (s:state) {struct c} : Prop := match c with
  | Seq a b => Scope k a s /\ forall t, step P (exec P k) a s = Ok (Normal,t) -> Scope k b t
  | Ite _ a b => Scope k a s /\ Scope k b s
  | While _ a => forall j u, Scope j a u
  | Call _ f es =>
      (f = "lv_node" -> Handle (heap s) (locals s 0)) /\
      (f = "lv_intern" -> forall vs, evalArgs es s = Ok vs -> Handle (heap s) (localsInit vs 0))
  | _ => True
  end.
Lemma trivial k c s : quiet c = true -> Scope k c s.
Proof.
  revert k s. induction c as
    [|x e|a j e|a j e|a IHa b IHb|test a IHa b IHb|test a IHa|
     |es|xs f args|e|g e|a tier j e|dest di src si n|dest di src si n|
     x src j e classes|a tier j e]; intros k s Safe; cbn [quiet] in Safe; cbn [Scope];try exact I.
  - apply andb_true_iff in Safe as [A B].
    split;[exact (IHa k s A)|intros t _;exact (IHb k t B)].
  - apply andb_true_iff in Safe as [A B]. exact (conj (IHa k s A) (IHb k s B)).
  - intros j u. exact (IHa _ _ Safe).
  - split;intro Eq;subst f;discriminate.
Qed.

Lemma skipped k test a s t :
  step P (exec P k) (Ite test a Skip) s = Ok (Normal,t) -> M.exits a = true ->
  evalC test s = Ok false /\ t = s.
Proof.
  intros Run Exit. cbn [step] in Run.
  destruct (evalC test s) as [[|]|err] eqn:E;cbn [bind] in Run.
  - exact (False_rect _ (M.no_normal _ _ _ _ Exit Run)).
  - injection Run as Eq. subst t. split;reflexivity.
  - discriminate.
Qed.
Lemma level k s :
  Handle (heap s) (locals s 0) -> R.Succ (heap s) ->
  Scope k (body AguaCheckerSourceFn0982) s.
Proof.
  intros Input Narrow. cbn [body AguaCheckerSourceFn0982].
  split;[split;[intro;exact Input|discriminate]|]. intros mid First.
  pose proof (L.node _ _ _ _ _ First) as Mem.
  destruct (D.called _ _ _ _ _ _ First) as (xs & vs & u & Eval & Call & Last).
  change (Ok [locals s 0] = Ok xs) in Eval. injection Eval as Values. subst xs.
  split;[apply trivial;reflexivity|]. intros next Zero.
  destruct (skipped _ _ _ _ _ Zero eq_refl) as [_ Back]. subst next.
  split;[apply trivial;reflexivity|]. intros next Four.
  destruct (skipped _ _ _ _ _ Four eq_refl) as [Tag Back]. subst next mid.
  change (Ok (X64Words.eqb (hd (W 0) vs) (W 4)) = Ok false) in Tag.
  injection Tag as No. apply X64Words.eqb_false in No.
  destruct (R.read _ _ _ _ _ Input Narrow Call No) as [A B].
  split.
  { split;[discriminate|]. intros _ left Args.
    change (Ok [hd (W 0) (tl vs)] = Ok left) in Args.
    injection Args as Values. subst left. rewrite Mem. exact A. }
  intros after Left.
  destruct (D.called _ _ _ _ _ _ Left) as (ins & outs & v & _ & Run & Last').
  pose proof (frame _ "lv_intern" _ _ _ _ eq_refl Run) as Keep.
  rewrite Mem in Keep. pose proof (@invoke_locals _ _ _ _ _ _ _ Run) as Loc.
  split;[apply trivial;reflexivity|]. intros next One.
  destruct (skipped _ _ _ _ _ One eq_refl) as [_ Back]. subst next after.
  split;[|intros;apply trivial;reflexivity].
  split;[discriminate|]. intros _ right Args.
  change (Ok [locals v 3] = Ok right) in Args.
  rewrite Loc in Args. injection Args as Values. subst right.
  exact (survive _ _ _ Keep B).
Qed.

Definition At owner n c s := owner = "lv_intern" ->
  match n with O => True | Datatypes.S k => Scope k c s end.
Section Root.
Variable root:string.
Variable fuel:nat.
Variable actual:list word.
Variable initial:mem.
Local Notation site := (Reach root fuel actual initial).
Hypothesis Outer : root <> "lv_intern".
Hypothesis Inputs : Seeds root fuel actual initial.
Hypothesis Narrow : Width root fuel actual initial.

Lemma enter n fd s :
  lookup P "lv_intern" = Some fd ->
  site "lv_intern" n (body fd) s ->
  Handle (heap s) (locals s 0) ->
  At "lv_intern" n (body fd) s.
Proof.
  intros Lookup Path Arg _. destruct n as [|k];[exact I|].
  rewrite L.code in Lookup. injection Lookup as Eq. subst fd.
  exact (level k s Arg (Narrow k s (@First _ _ _ _ _ _ _ _ _ Path))).
Qed.
Lemma path owner n c s : site owner n c s -> At owner n c s.
Proof.
  intro Path. induction Path as
    [fd Lookup|owner k a b s Path IH|owner k a b s mid Path IH Prefix
    |owner k test a b s value Path IH Guard|owner k test a s Path IH Guard
    |owner k test a s mid Path IH Guard Body
    |owner k outputs f args s values fd Path IH Args Lookup].
  - intro Eq. exact (False_rect _ (Outer Eq)).
  - intro Eq. exact (proj1 (IH Eq)).
  - intro Eq. exact (proj2 (IH Eq) mid Prefix).
  - intro Eq. destruct value;[exact (proj1 (IH Eq))|exact (proj2 (IH Eq))].
  - intro Eq. exact (IH Eq k s).
  - intro Eq. destruct k as [|k];[exact I|exact (IH Eq)].
  - intro Eq. subst f.
    refine (enter _ _ _ Lookup (@Descend _ _ _ _ _ _ _ _ _ _ _ _ Path Args Lookup) _ eq_refl).
    destruct (String.eqb owner "lv_intern") eqn:Own.
    + exact (proj2 (IH (proj1 (String.eqb_eq _ _) Own)) eq_refl _ Args).
    + refine (Inputs _ _ _ _ _ _ Path _ Args). intro Same. subst owner. discriminate Own.
Qed.
Theorem raw : O.Raw root fuel actual initial.
Proof.
  intros k s x Path Temp.
  exact (False_rect _ (not_param _ _ _ (proj1 (path _ _ _ _ Path eq_refl) eq_refl) Temp)).
Qed.
End Root.
End AguaLPendingTempRoute.
Print Assumptions AguaLPendingTempRoute.raw.
