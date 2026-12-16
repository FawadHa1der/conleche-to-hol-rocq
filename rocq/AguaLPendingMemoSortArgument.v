(** The ilpl_put payload is the successful lv_sub_int result. The
    intervening guard and second ilpl_find preserve that register and
    its heap. No assumptions on the find result or on hits are needed. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads
  AguaLArenaMemoFindFunction AguaLPendingWorkerGraphEffects AguaLPendingPinReadLevel
  AguaLPendingLqPath AguaLPendingMemoSortHits AguaLPendingKeyScope
  AguaCheckerSourceProgram AguaCheckerSourcePart047.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads
  AguaLPendingWorkerGraphEffects AguaLPendingLqPath AguaLArenaMemoFindFunction.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingMemoSortArgument.
Local Notation P := AguaCheckerSourceProgram.
Module H := AguaLPendingMemoSortHits.
Module K := AguaLPendingKeyScope.

Definition sub := Call [8%nat] "lv_sub_int" [Var 0;Var 1;Var 2;Var 3;Var 4].
Definition bound_test := Compare Ule (Const (W 4294967296)) (Var 8).
Definition guard := Ite bound_test (Stop (Const (W 0))) Skip.
Definition args := [Var 0;Const (W 0);Var 8;Var 5;Var 6].
Definition put := Call [9%nat] "ilpl_put" args.
Definition Input f es s := f = "ilpl_put" ->
  forall vs, evalArgs es s = Ok vs -> Readable (heap s) (localsInit vs 2).
Definition Value s := Readable (heap s) (locals s 8).

Local Opaque AguaCheckerSourceProgram W U run exec invoke ld64.
Lemma checked k s u : Value s -> step P (exec P k) guard s = Ok (Normal,u) -> Value u.
Proof.
  intros Read Run. unfold guard in Run. cbn [step evalE] in Run.
  destruct (evalC bound_test s) as [[|]|err];cbn [bind] in Run;try discriminate.
  injection Run as Eq. subst u. exact Read.
Qed.
Lemma lookup_again k s u :
  Value s -> step P (exec P k) H.find s = Ok (Normal,u) -> Value u.
Proof.
  intros Read Run. unfold H.find in Run.
  destruct (AguaLPendingPinReadLevel.called _ _ _ _ _ _ Run)
    as (xs & vs & t & Args & Call & Last).
  change (Ok [locals s 0;W 0] = Ok xs) in Args. injection Args as Eq. subst xs.
  destruct (memo_find_invoke P "ilpl_find" H.schema k s _ _ vs t H.find_code Call)
    as (_ & Same & _). subst u t. exact Read.
Qed.
Lemma stored s : Value s -> Input "ilpl_put" args s.
Proof.
  intros Read _ vs Eval. cbn [args evalArgs evalE bind] in Eval.
  injection Eval as Eq. subst vs. exact Read.
Qed.

(** This form can run in a simultaneous induction. In the call rule
    only the lv_sub_int subcall needs its result premise. *)
Definition Completed k c s t :=
  forall xs es, c = Call xs "lv_sub_int" es ->
  forall values replies u, evalArgs es s = Ok values ->
    invoke P (exec P k) "lv_sub_int" values s = Ok (replies,u) ->
    t = setLocs u xs replies -> K.Result "lv_sub_int" replies (heap u).
Fixpoint Scope (k:nat) (c:stmt) (s:state) {struct c} : Prop := match c with
  | Seq a b => Scope k a s /\ forall t, step P (exec P k) a s = Ok (Normal,t) ->
      Completed k a s t -> Scope k b t
  | Ite test a b => forall flag, evalC test s = Ok flag ->
      if flag then Scope k a s else Scope k b s
  | While _ a => forall j u, Scope j a u
  | Call _ f es => Input f es s
  | _ => True
  end.
Lemma enter k s : Scope k (body AguaCheckerSourceFn1515) s.
Proof.
  cbn [body AguaCheckerSourceFn1515].
  split;[intros Eq;discriminate|]. intros a _ _. split;[intros [|] _;exact I|].
  intros b _ _. split;[intros Eq;discriminate|]. intros c Run Result.
  assert (Read : Value c).
  { destruct (AguaLPendingPinReadLevel.called _ _ _ _ _ _ Run)
      as (values & replies & u & Eval & Call & Last).
    pose proof (Result _ _ eq_refl _ _ _ Eval Call Last) as Returned.
    subst c. exact (Returned eq_refl). }
  split;[intros [|] _;exact I|]. intros d Guard _.
  split;[intros Eq;discriminate|]. intros e Lookup _.
  split;[exact (stored e (lookup_again k d e (checked k c d Read Guard) Lookup))|].
  intros;exact I.
Qed.

Fixpoint quiet c := match c with
  | Seq a b | Ite _ a b => quiet a && quiet b
  | While _ a => quiet a
  | Call _ f _ => negb (String.eqb f "ilpl_put")
  | _ => true
  end.
Definition check (p:program) := forallb (fun e =>
  String.eqb (fst e) "sl_memo" || quiet (body (snd e))) p.
Lemma closed p : check p = true -> forall f fd, lookup p f = Some fd ->
  String.eqb f "sl_memo" || quiet (body fd) = true.
Proof.
  induction p as [|[key decl] rest IH];intros Program owner fd Lookup;[discriminate|].
  cbn [check forallb fst snd] in Program. apply andb_true_iff in Program as [Head Tail].
  cbn [lookup] in Lookup. destruct (String.eqb owner key) eqn:Match.
  - apply String.eqb_eq in Match. subst owner. injection Lookup as Eq. subst fd. exact Head.
  - exact (IH Tail _ _ Lookup).
Qed.
Lemma verified : check P = true.
Proof. vm_compute. reflexivity. Qed.
Lemma free k c s : quiet c = true -> Scope k c s.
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
  pose proof (closed _ verified _ _ Lookup) as Check. apply orb_true_iff in Check as [Owner|Quiet].
  - apply String.eqb_eq in Owner. subst f. rewrite H.code in Lookup. injection Lookup as Eq.
    subst fd. exact (enter _ _).
  - exact (free _ _ _ Quiet).
Qed.
End AguaLPendingMemoSortArgument.
Print Assumptions AguaLPendingMemoSortArgument.fresh.
