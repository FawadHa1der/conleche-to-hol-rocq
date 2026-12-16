(** Follow the two expression-backed lvl_eq_c inputs. quick_defeq checks
    the sort tag before entering quick_sort. proof_irrel_half reads a
    guarded sort row directly. Neither route uses a comparison result. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLBceLoads
  AguaLArenaPromotionList AguaLPendingLqPath AguaLPendingLevelMemo
  AguaLPendingMissEffects AguaLPendingMissScope AguaLPendingExprRows
  AguaCheckerSourceData AguaCheckerSourcePart042 AguaCheckerSourceProgram.
Import ListNotations X64Words X64CompilerBin AguaL AguaLBceLoads
  AguaLArenaPromotionList AguaLPendingLqPath AguaLPendingExprRows.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingExprRoutes.
Local Notation P := AguaCheckerSourceProgram.
Module M := AguaLPendingMissScope.

Definition consumer o := String.eqb o "quick_sort" || String.eqb o "proof_irrel_half".
Definition marked f := consumer f || String.eqb f "quick_defeq".
Definition use o f := consumer o && String.eqb f "lvl_eq_c".
Definition input f vs := f = "quick_sort" -> Tag (hd (W 0) vs).
Definition target o f s vs :=
  input f vs /\ (use o f = true -> exists u i, Row (heap s) u i (hd (W 0) vs)).
Fixpoint usual o c := match c with
  | Seq a b | Ite _ a b => usual o a && usual o b
  | While _ a => usual o a
  | Call _ f _ => negb (String.eqb f "quick_sort" || use o f)
  | _ => true
  end.
Fixpoint Scope o (k:nat) (c:stmt) s {struct c} : Prop := match c with
  | Seq a b => Scope o k a s /\ forall mid,
      step P (exec P k) a s = Ok (Normal,mid) -> Scope o k b mid
  | Ite test a b => forall value, evalC test s = Ok value ->
      if value then Scope o k a s else Scope o k b s
  | While _ a => forall j u, Scope o j a u
  | Call _ f args => forall vs, evalArgs args s = Ok vs -> target o f s vs
  | _ => True
  end.

Definition check (p:program) := forallb
  (fun e => marked (fst e) || usual (fst e) (body (snd e))) p.
Lemma checked : check P = true.
Proof. vm_compute;reflexivity. Qed.
Lemma closed p : check p = true -> forall o fd, lookup p o = Some fd ->
  marked o = false -> usual o (body fd) = true.
Proof.
  induction p as [|[name decl] rest IH];intros All o fd Found No; [discriminate|].
  cbn [check forallb fst snd] in All. apply andb_true_iff in All as [Head Tail].
  cbn [lookup] in Found. destruct (String.eqb o name) eqn:E.
  - apply String.eqb_eq in E. subst o. injection Found as Same. subst fd.
    rewrite No in Head. exact Head.
  - exact (IH Tail _ _ Found No).
Qed.
Lemma plain o k c s : usual o c = true -> Scope o k c s.
Proof.
  revert k s. induction c as
    [|x e|a j e|a j e|a IHa b IHb|test a IHa b IHb|test a IHa|
     |es|xs f args|e|g e|a tier j e|dest di src si n|dest di src si n|
     x src j e classes|a tier j e];
    intros k s Safe; cbn [usual] in Safe; cbn [Scope]; try exact I.
  - apply andb_true_iff in Safe as [A B].
    split; [exact (IHa _ _ A)|intros mid _; exact (IHb _ _ B)].
  - apply andb_true_iff in Safe as [A B]. intros v _.
    destruct v; [exact (IHa _ _ A)|exact (IHb _ _ B)].
  - intros t u. exact (IHa _ _ Safe).
  - intros vs _. apply negb_true_iff in Safe. apply orb_false_iff in Safe as [NotSort NotUse].
    split; [intros Eq;subst f;discriminate NotSort|intro Eq;congruence].
Qed.
Lemma sorts_code : lookup P "quick_sort" = Some AguaCheckerSourceFn1369.
Proof. reflexivity. Qed.
Lemma proof_code : lookup P "proof_irrel_half" = Some AguaCheckerSourceFn1359.
Proof. reflexivity. Qed.
Lemma quick_code : lookup P "quick_defeq" = Some AguaCheckerSourceFn1366.
Proof. reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram W U run exec invoke ld64 ldc X64Words.eqb.

Lemma call o k xs f args b s :
  usual o (Call xs f args) = true ->
  (forall values vs t, evalArgs args s = Ok values ->
   run P k f values (heap s) = Ok (vs,t) ->
   Scope o k b (setLocs (State t (locals s)) xs vs)) ->
  Scope o k (Seq (Call xs f args) b) s.
Proof.
  intros Quiet Next. split;[apply plain;exact Quiet|]. intros mid Run.
  cbn [step] in Run. destruct (bind_ok Run) as [values [Args H]].
  rewrite invoke_from_run in H.
  destruct (run P k f values (heap s)) as [[vs t]|err] eqn:Call;[|discriminate].
  injection H as Last. subst mid. exact (Next _ _ _ Args Call).
Qed.
Lemma assign o k x e b s :
  (forall v, evalE e s = Ok v -> Scope o k b (setLoc s x v)) ->
  Scope o k (Seq (Assign x e) b) s.
Proof.
  intro Next. split;[exact I|]. intros mid Run. cbn [step] in Run.
  destruct (bind_ok Run) as [v [Read End]]. injection End as Last. subst mid. now apply Next.
Qed.
Lemma guard o k test a b s :
  usual o a = true -> M.exits a = true ->
  (evalC test s = Ok false -> Scope o k b s) ->
  Scope o k (Seq (Ite test a Skip) b) s.
Proof.
  intros Quiet Out Next. split.
  - intros v _. destruct v;[apply plain;exact Quiet|exact I].
  - intros mid Run. cbn [step] in Run.
    destruct (evalC test s) as [[|]|err] eqn:Test; cbn [bind] in Run.
    + exact (False_rect _ (M.no_normal _ _ _ _ Out Run)).
    + injection Run as Last. subst mid. exact (Next eq_refl).
    + discriminate.
Qed.
Local Ltac any_call := apply call; [reflexivity|intros ? ? ? _ _].
Local Ltac any_guard := apply guard; [reflexivity|reflexivity|intros _].
Local Ltac done_row Evidence :=
  split;[|intros;apply plain;reflexivity];
  let vs := fresh "args" in let A := fresh "Actual" in
  let Eq := fresh "SameArgs" in
  intros vs A; cbn [evalArgs evalE bind] in A;injection A as Eq;subst vs;
  split;[intro;discriminate|intro;exact Evidence].

Lemma proof_site k s : Scope "proof_irrel_half" k (body AguaCheckerSourceFn1359) s.
Proof.
  cbn [body AguaCheckerSourceFn1359].
  any_call. any_call. apply call;[reflexivity|intros whargs whvalues whmem _ _].
  any_guard. apply assign. intros u TierRead.
  change (Ok (Tier (hd (W 0) whvalues)) = Ok u) in TierRead. injection TierRead as E. subst u.
  apply assign. intros i _. apply guard;[reflexivity|reflexivity|intro Open].
  apply guard;[reflexivity|reflexivity|intro Count].
  apply assign. intros x Read.
  pose proof (row whmem (hd (W 0) whvalues) i x Open Count Read) as Seen.
  apply call;[reflexivity|intros pargs pvs pt PArgs PCall].
  cbn [evalArgs evalE bind] in PArgs. injection PArgs as Same. subst pargs.
  destruct (AguaLPendingLevelMemo.pin _ _ _ _ PCall) as [Eq _].
  cbn [heap setLocs setLoc] in Eq. subst pt.
  assert (Found:exists u j, Row whmem u j x) by (eexists;eexists;exact Seen).
  done_row Found.
Qed.
Lemma sort_site k s :
  Tag (locals s 0) -> Scope "quick_sort" k (body AguaCheckerSourceFn1369) s.
Proof.
  intro Sort. cbn [body AguaCheckerSourceFn1369].
  apply call;[reflexivity|intros args fields m Args Call].
  cbn [evalArgs evalE bind] in Args. injection Args as Eq. subst args.
  destruct (view _ _ _ _ _ Sort Call) as [First Read]. subst m.
  apply call;[reflexivity|intros args2 vs t Args2 Call2].
  cbn [evalArgs evalE bind] in Args2. injection Args2 as Eq2. subst args2.
  pose proof (unchanged _ _ _ _ _ Call2) as Last.
  cbn [setLocs setLoc heap] in Last. subst t.
  done_row Read.
Qed.
Lemma quick k s : Scope "quick_defeq" k (body AguaCheckerSourceFn1366) s.
Proof.
  cbn [body AguaCheckerSourceFn1366]. any_guard.
  apply assign. intros tag Read. any_guard.
  split;[|intros;apply plain;reflexivity]. intros outcome Test.
  destruct outcome;[|exact I].
  cbn [evalC evalCmp evalE bind setLoc locals Nat.eqb] in Test.
  injection Test as Match. apply X64Words.eqb_spec in Match. subst tag.
  split;[|intros;exact I]. intros vs Args.
  cbn [evalArgs evalE bind] in Args. injection Args as Same. subst vs.
  split;[intro;exact Read|intro No;discriminate No].
Qed.

Lemma bodies o fd k t vs :
  lookup P o = Some fd -> input o vs ->
  Scope o k (body fd) (State t (localsInit vs)).
Proof.
  intros Lookup Args. destruct (marked o) eqn:E.
  2: { apply plain. exact (closed _ checked _ _ Lookup E). }
  unfold marked,consumer in E. apply orb_true_iff in E as [Two|Quick].
  - apply orb_true_iff in Two as [Sort|ProofSite].
    + apply String.eqb_eq in Sort. subst o. rewrite sorts_code in Lookup.
      injection Lookup as Eq. subst fd. apply sort_site.
      specialize (Args eq_refl). destruct vs;exact Args.
    + apply String.eqb_eq in ProofSite. subst o. rewrite proof_code in Lookup.
      injection Lookup as Eq. subst fd. apply proof_site.
  - apply String.eqb_eq in Quick. subst o. rewrite quick_code in Lookup.
    injection Lookup as Eq. subst fd. apply quick.
Qed.
Definition AtFuel o n c s := match n with O => True | Datatypes.S k => Scope o k c s end.
Theorem path root fuel args m owner n c s :
  input root args ->
  Reach root fuel args m owner n c s -> AtFuel owner n c s.
Proof.
  intros Entry Path. induction Path as
    [fd Lookup|owner k a b s Path IH|owner k a b s mid Path IH Prefix
    |owner k test a b s value Path IH Guard|owner k test a s Path IH Guard
    |owner k test a s mid Path IH Guard Body
    |owner k outputs f es s vs fd Path IH Args Lookup].
  - destruct fuel as [|k];[exact I|]. exact (bodies _ _ _ _ _ Lookup Entry).
  - exact (proj1 IH).
  - exact (proj2 IH mid Prefix).
  - specialize (IH value Guard). destruct value;exact IH.
  - exact (IH k s).
  - destruct k;[exact I|exact IH].
  - destruct k;[exact I|]. exact (bodies _ _ _ _ _ Lookup (proj1 (IH vs Args))).
Qed.

Theorem operand root fuel args m owner k outputs a b s x z :
  input root args ->
  Reach root fuel args m owner (Datatypes.S k) (Call outputs "lvl_eq_c" [a;b]) s ->
  (owner = "proof_irrel_half" \/ owner = "quick_sort") ->
  evalArgs [a;b] s = Ok [x;z] ->
  exists u i, Row (heap s) u i x.
Proof.
  intros Entry Path Site Args.
  pose proof (proj2 (path _ _ _ _ _ _ _ _ Entry Path [x;z] Args)) as Read.
  destruct Site as [Eq|Eq];subst owner;exact (Read eq_refl).
Qed.
End AguaLPendingExprRoutes.
Print Assumptions AguaLPendingExprRoutes.operand.
