(** The generated arithmetic dispatch has exactly one producer of
    nat_op_result arguments. Follow its two whnf calls and both raw reads.
    Only that dispatch can call either wrapper that reuses an argument. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLBceLoads AguaLArenaPromotionList
  AguaLPendingLqPath AguaLPendingOperandRows
  AguaCheckerSourceProgram AguaLPendingOperandRaw AguaLPendingPersistentCode
  AguaCheckerSourcePart044 AguaCheckerSourcePart034.
Import ListNotations X64Words AguaL AguaLStage AguaLBceLoads AguaLArenaPromotionList
  AguaLPendingLqPath AguaLPendingOperandRows.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingOperandRouting.
Local Notation P := AguaCheckerSourceProgram.

Module C := AguaLPendingPersistentCode.
Definition wrapper f := String.eqb f "nat_mod_lit" || String.eqb f "nat_gcd_lit".
Definition dispatch f := String.eqb f "nat_op_result".
Definition source f := String.eqb f "reduce_nat_op".
Definition Pair m (get : nat -> word) :=
  Saved m (get 0%nat) (get 1%nat) /\ Saved m (get 2%nat) (get 3%nat).
Definition Inputs f m vs :=
  (dispatch f = true -> Pair m (fun i => localsInit vs (Datatypes.S i))) /\
  (wrapper f = true -> Pair m (localsInit vs)).
Fixpoint plain c := match c with
  | Seq a b | Ite _ a b => plain a && plain b
  | While _ a => plain a
  | Call _ f _ => negb (dispatch f || wrapper f)
  | _ => true
  end.
Fixpoint Scope (k:nat) (c:stmt) (s:state) : Prop := match c with
  | Seq a b => Scope k a s /\ forall mid,
      step P (exec P k) a s = Ok (Normal,mid) -> Scope k b mid
  | Ite _ a b => Scope k a s /\ Scope k b s
  | While _ a => plain a = true
  | Call _ f args => forall vs, evalArgs args s = Ok vs -> Inputs f (heap s) vs
  | _ => True
  end.

Lemma usual k c s : plain c = true -> Scope k c s.
Proof.
  revert s. induction c as
    [|x e|a j e|a j e|a IHa b IHb|test a IHa b IHb|test a IHa|
     |es|xs f args|e|g e|a tier j e|dest di src si n|dest di src si n|
     x src j e classes|a tier j e];
    intros s Safe; cbn [plain] in Safe; cbn [Scope]; try exact I.
  - apply andb_true_iff in Safe as [A B].
    split; [exact (IHa _ A)|intros mid _; exact (IHb _ B)].
  - apply andb_true_iff in Safe as [A B]. exact (conj (IHa _ A) (IHb _ B)).
  - exact Safe.
  - intros vs _. apply negb_true_iff in Safe. apply orb_false_iff in Safe as [D Wp].
    split;intro E;[rewrite D in E|rewrite Wp in E];discriminate.
Qed.

Definition policy (p:program) :=
  forallb (fun e => source (fst e) || dispatch (fst e) || plain (body (snd e))) p.
Lemma checked : policy P = true.
Proof. vm_compute;reflexivity. Qed.
Lemma closed p : policy p = true -> forall owner fd,
  lookup p owner = Some fd -> source owner = false -> dispatch owner = false ->
  plain (body fd) = true.
Proof.
  induction p as [|[key decl] rest IH]; intros Program owner fd Lookup No Other; [discriminate|].
  cbn [policy forallb fst snd] in Program. apply andb_true_iff in Program as [Head Tail].
  cbn [lookup] in Lookup. destruct (String.eqb owner key) eqn:E.
  - apply String.eqb_eq in E. subst owner. injection Lookup as Same. subst fd.
    rewrite No,Other in Head. exact Head.
  - exact (IH Tail owner fd Lookup No Other).
Qed.
Lemma source_code : lookup P "reduce_nat_op" = Some AguaCheckerSourceFn1412.
Proof. reflexivity. Qed.
Lemma dispatch_code : lookup P "nat_op_result" = Some AguaCheckerSourceFn1105.
Proof. reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram exec invoke run W U.

Lemma next k cond a b s : C.returns a = true ->
  Scope k a s -> Scope k b s -> Scope k (Seq (Ite cond a Skip) b) s.
Proof.
  intros Ret Inside Rest. split; [exact (conj Inside I)|]. intros mid Prefix.
  cbn [step] in Prefix. destruct (evalC cond s) as [[|]|err];cbn [bind] in Prefix.
  - exact (False_rect _ (C.returns_no_normal _ _ _ _ _ Ret Prefix)).
  - injection Prefix as Same. subst mid. exact Rest.
  - discriminate Prefix.
Qed.
Lemma after_stop k cond b s :
  Scope k b s -> Scope k (Seq (Ite cond (Stop (Const (W 0))) Skip) b) s.
Proof.
  intro Rest. split;[apply usual;reflexivity|]. intros mid Prefix.
  cbn [step] in Prefix. destruct (evalC cond s) as [[|]|err];cbn [evalE bind] in Prefix;
    try discriminate Prefix.
  injection Prefix as Same. subst mid. exact Rest.
Qed.

Local Ltac reduce H :=
  cbn [step evalC evalCmp evalE evalArgs bind heap locals localsInit nth
    setHeap setLocs setLoc Nat.eqb hd tl] in H.
Lemma target k f xs es s :
  Pair (heap s) (fun i => locals s (Datatypes.S i)) -> dispatch f = false ->
  Scope k (Seq (Call xs f [Var 1;Var 2;Var 3;Var 4]) (Return es)) s.
Proof.
  intros Args Other. split;[|intros;exact I]. intros vs Values.
  reduce Values. injection Values as Same. subst vs. split.
  - intro Bad. rewrite Other in Bad. discriminate.
  - intros _. exact Args.
Qed.
Lemma router k s :
  Pair (heap s) (fun i => locals s (Datatypes.S i)) ->
  Scope k (body AguaCheckerSourceFn1105) s.
Proof.
  intro Args. cbn [body AguaCheckerSourceFn1105]. apply after_stop.
  do 6 (apply next;[reflexivity|apply usual;reflexivity|]).
  do 2 (apply next;[reflexivity|apply target;[exact Args|reflexivity]|]).
  apply usual;reflexivity.
Qed.

Lemma producer k s : Scope k (body AguaCheckerSourceFn1412) s.
Proof.
  cbn [body AguaCheckerSourceFn1412].
  split;[apply usual;reflexivity|].
  intros mid Body. reduce Body. rewrite invoke_from_run in Body. reduce Body.
  destruct (run P k "whnf" [locals s 0;locals s 1;locals s 2;locals s 4] (heap s))
    as [[wh1 m]|err] eqn:FirstRead;reduce Body;[|discriminate].
  injection Body as Done. subst mid.
  split;[apply usual;reflexivity|].
  intros mid Body. reduce Body. rewrite invoke_from_run in Body. reduce Body.
  destruct (run P k "raw_nat_lit" [hd (W 0) wh1] m)
    as [[read1 t]|err] eqn:LeftRead;reduce Body;[|discriminate].
  injection Body as Done. subst mid.
  destruct (AguaLPendingOperandRaw.raw _ _ _ _ _ LeftRead) as [Same A]. subst t.
  apply next;[reflexivity|apply usual;reflexivity|].
  split;[apply usual;reflexivity|].
  intros mid Body. reduce Body. rewrite invoke_from_run in Body. reduce Body.
  destruct (run P k "whnf" [locals s 0;locals s 1;locals s 2;locals s 5] m)
    as [[wh2 u]|err] eqn:SecondRead;reduce Body;[|discriminate].
  injection Body as Done. subst mid.
  split;[apply usual;reflexivity|].
  intros mid Body. reduce Body. rewrite invoke_from_run in Body. reduce Body.
  destruct (run P k "raw_nat_lit" [hd (W 0) wh2] u)
    as [[read2 v]|err] eqn:RightRead;reduce Body;[|discriminate].
  injection Body as Done. subst mid.
  destruct (AguaLPendingOperandRaw.raw _ _ _ _ _ RightRead) as [Same B]. subst v.
  apply next;[reflexivity|apply usual;reflexivity|].
  split;[|intros;exact I]. intros vs Values. reduce Values. injection Values as Eq. subst vs.
  split;[intros _|intro Bad;discriminate Bad].
  exact (conj (transfer _ _ _ _ (whnf _ _ _ _ _ SecondRead) A) B).
Qed.

Lemma bodies f fd k m vs :
  lookup P f = Some fd -> Inputs f m vs -> Scope k (body fd) (State m (localsInit vs)).
Proof.
  intros Lookup Inps. destruct (source f) eqn:From.
  - unfold source in From. apply String.eqb_eq in From. subst f.
    rewrite source_code in Lookup. injection Lookup as Same. subst fd. apply producer.
  - destruct (dispatch f) eqn:Router.
    + unfold dispatch in Router. apply String.eqb_eq in Router. subst f.
      rewrite dispatch_code in Lookup. injection Lookup as Same. subst fd.
      apply router. exact (proj1 Inps eq_refl).
    + exact (usual _ _ _ (closed _ checked _ _ Lookup From Router)).
Qed.
Definition AtFuel n c s := match n with O => True | Datatypes.S k => Scope k c s end.
Section Root.
Variable root : string.
Variable fuel : nat.
Variable actual : list word.
Variable initial : mem.
Local Notation site := (Reach root fuel actual initial).
Hypothesis Root : Inputs root initial actual.
Lemma path owner n c s : site owner n c s -> AtFuel n c s.
Proof.
  intro Path. induction Path as
    [fd Lookup|owner k a b s Path IH|owner k a b s mid Path IH Prefix
    |owner k test a b s value Path IH Cond|owner k test a s Path IH Cond
    |owner k test a s mid Path IH Cond Body
    |owner k outputs f args s values fd Path IH Args Lookup].
  - destruct fuel as [|k]; [exact I|]. exact (bodies _ _ _ _ _ Lookup Root).
  - exact (proj1 IH).
  - exact (proj2 IH mid Prefix).
  - destruct value; [exact (proj1 IH)|exact (proj2 IH)].
  - exact (usual k a s IH).
  - destruct k; [exact I|exact IH].
  - destruct k as [|j]; [exact I|].
    exact (bodies f fd j (heap s) values Lookup (IH _ Args)).
Qed.
Theorem pair owner k outputs f args s values :
  site owner (Datatypes.S k) (Call outputs f args) s ->
  evalArgs args s = Ok values -> wrapper f = true -> Pair (heap s) (localsInit values).
Proof. intros Path Args. exact (proj2 (path _ _ _ _ Path _ Args)). Qed.
End Root.
End AguaLPendingOperandRouting.
