(** Follow pointers selected by find_proj to the two level-comparison
    sites that use EREC fields. Each sequence passes its actual successor
    state. The loop invariant starts afresh for each find_proj. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLBceLoads AguaLArenaPromotionList
  AguaLPendingMissTables AguaLPendingMissLookup AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLBceLoads AguaLArenaPromotionList
  AguaLPendingMissTables AguaLPendingMissLookup.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingMissScope.
Local Notation P := AguaCheckerSourceProgram.

Definition route f :=
  if String.eqb f "fire_ok" then Some 0%nat else
  if String.eqb f "infer_proj_at" then Some 7%nat else
  if String.eqb f "reduce_proj_head" || String.eqb f "reduce_proj_fire"
  then Some 3%nat else None.
Definition use owner f := String.eqb f "lvl_eq_c" &&
  (String.eqb owner "fire_ok" || String.eqb owner "infer_proj_at").
Definition input m f vs := forall i, route f = Some i -> Row m (localsInit vs i).
Definition field m x := exists p, Row m p /\ ld64 m (tier0 136) (add p (W 8)) = Ok x.
Definition target m owner f s vs :=
  input m f vs /\ (use owner f = true -> Frame m (heap s) -> field m (hd (W 0) vs)).
Fixpoint plain owner c := match c with
  | Seq a b | Ite _ a b => plain owner a && plain owner b
  | While _ a => plain owner a
  | Call _ f _ => match route f with Some _ => false | None => negb (use owner f) end
  | _ => true
  end.
Fixpoint Scope m owner (k:nat) (c:stmt) (s:state) : Prop := match c with
  | Seq a b => Scope m owner k a s /\ forall mid, Frame m (heap s) ->
      step P (exec P k) a s = Ok (Normal,mid) -> Scope m owner k b mid
  | Ite _ a b => Scope m owner k a s /\ Scope m owner k b s
  | While _ a => forall j u, Scope m owner j a u
  | Call _ f args => forall vs, evalArgs args s = Ok vs -> target m owner f s vs
  | _ => True
  end.
Lemma usual m owner k c s : plain owner c = true -> Scope m owner k c s.
Proof.
  revert k s. induction c as
    [|x e|a j e|a j e|a IHa b IHb|test a IHa b IHb|test a IHa|
     |es|xs f args|e|g e|a tier j e|dest di src si n|dest di src si n|
     x src j e classes|a tier j e];
    intros k s Safe; cbn [plain] in Safe; cbn [Scope]; try exact I.
  - apply andb_true_iff in Safe as [A B].
    split; [exact (IHa _ _ A)|intros mid _ _; exact (IHb _ _ B)].
  - apply andb_true_iff in Safe as [A B]. exact (conj (IHa _ _ A) (IHb _ _ B)).
  - intros t u. exact (IHa _ _ Safe).
  - intros vs _. destruct (route f) eqn:E; [discriminate|].
    apply negb_true_iff in Safe. split.
    + intros i R. rewrite E in R. discriminate.
    + intro U. rewrite Safe in U. discriminate.
Qed.

Local Opaque AguaCheckerSourceProgram W U run exec invoke ld64 X64Words.eqb.
Lemma assign m o k x e b s :
  (forall v, Scope m o k b (setLoc s x v)) ->
  Scope m o k (Seq (Assign x e) b) s.
Proof.
  intro Next. split; [exact I|]. intros t _ Run. cbn [step] in Run.
  destruct (bind_ok Run) as [v [_ End]]. injection End as Last. subst t. apply Next.
Qed.
Lemma skip_call m o k xs f args b s :
  plain o (Call xs f args) = true ->
  (forall t vs, Scope m o k b (setLocs (State t (locals s)) xs vs)) ->
  Scope m o k (Seq (Call xs f args) b) s.
Proof.
  intros Quiet Next. split; [apply usual; exact Quiet|].
  intros mid _ Run. cbn [step] in Run. destruct (bind_ok Run) as [values [_ H]].
  rewrite invoke_from_run in H.
  destruct (run P k f values (heap s)) as [[vs t]|err];[|discriminate].
  injection H as Last. subst mid. apply Next.
Qed.
Lemma either_call m o k test xs f args g es b s :
  plain o (Ite test (Call xs f args) (Call xs g es)) = true ->
  (forall t vs, Scope m o k b (setLocs (State t (locals s)) xs vs)) ->
  Scope m o k (Seq (Ite test (Call xs f args) (Call xs g es)) b) s.
Proof.
  intros Quiet Next. split; [apply usual; exact Quiet|]. intros mid F Run.
  cbn [step] in Run. destruct (bind_ok Run) as [v [_ H]]. apply andb_true_iff in Quiet as [A B].
  destruct v.
  - exact (proj2 (skip_call m o k xs f args b s A Next) mid F H).
  - exact (proj2 (skip_call m o k xs g es b s B Next) mid F H).
Qed.

Fixpoint exits c := match c with
  | Seq _ b => exits b
  | Return _ | Stop _ => true
  | _ => false
  end.
Lemma no_normal k c s t : exits c = true -> step P (exec P k) c s = Ok (Normal,t) -> False.
Proof.
  revert s. induction c as [|x e|a i e|a i e|a IHa b IHb|test a IHa b IHb|test a IHa|
    |es|xs f args|e|g e|a tier i e|dest di source si n|dest di source si n|x source i e classes|a tier i e];
    intros s Out Run; cbn [exits] in Out; try discriminate Out; cbn [step] in Run.
  - destruct (bind_ok Run) as [[r mid] [_ Tail]]. destruct r;try discriminate.
    exact (IHb mid Out Tail).
  - destruct (evalArgs es s);discriminate.
  - destruct (evalE e s);discriminate.
Qed.
Lemma guard m o k test a b s :
  plain o a = true -> exits a = true -> Scope m o k b s ->
  Scope m o k (Seq (Ite test a Skip) b) s.
Proof.
  intros Quiet Out Next. split; [exact (conj (usual _ _ _ _ _ Quiet) I)|].
  intros mid _ Run. cbn [step] in Run.
  destruct (evalC test s) as [[|]|err];cbn [bind] in Run.
  - exact (False_rect _ (no_normal k a s mid Out Run)).
  - injection Run as Last. subst mid. exact Next.
  - discriminate.
Qed.
Lemma producer m o k i j a b c bad rest s :
  Nat.eqb i j = false -> plain o bad = true -> exits bad = true ->
  (forall t vs, Row m (hd (W 0) (tl vs)) ->
    Scope m o k rest (setLocs (State t (locals s)) [i;j] vs)) ->
  Scope m o k
    (Seq (Call [i;j] "find_proj" [Var a;Var b;Var c])
      (Seq (Ite (Compare Eq (Var i) (Const (W 0))) bad Skip) rest)) s.
Proof.
  intros Dist Quiet Out Next. split;[apply usual;reflexivity|].
  intros mid F Run. cbn [step evalArgs evalE bind] in Run. rewrite invoke_from_run in Run.
  destruct (run P k "find_proj" [locals s a;locals s b;locals s c] (heap s))
    as [[vs t]|err] eqn:Call;[|discriminate].
  injection Run as End. subst mid. split;[exact (conj (usual _ _ _ _ _ Quiet) I)|].
  intros after _ Test. cbn [step evalC evalCmp evalE locals setLocs setLoc bind] in Test.
  rewrite Dist,Nat.eqb_refl in Test.
  destruct (X64Words.eqb (hd (W 0) vs) (W 0)) eqn:Flag.
  - exact (False_rect _ (no_normal k bad _ after Out Test)).
  - injection Test as Last. subst after. apply Next.
    exact (transfer _ _ _ F (found _ _ _ _ _ _ _ Call (proj1 (X64Words.eqb_false _ _) Flag))).
Qed.
End AguaLPendingMissScope.
