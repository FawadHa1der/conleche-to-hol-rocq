(** Track the one environment pointer passed to the recursor, then
    its base/count pair and the unconsumed suffix inside slp_go.
    Adapted from AguaLPendingExprNames. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLBceLoads AguaLArenaPromotionList
  AguaLPendingPersistentCode AguaLPendingLqPath AguaLPendingPinLevelPath
  AguaLPendingNameFrame AguaLPendingNameFields AguaLPendingParamVectors AguaCheckerSourceProgram.
Import ListNotations X64Words X64CompilerBin AguaL AguaLBceLoads AguaLArenaPromotionList
  AguaLPendingPersistentCode AguaLPendingLqPath AguaLPendingNameFrame AguaLPendingNameFields.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingParamSlpScope.
Local Notation P := AguaCheckerSourceProgram.
Module V := AguaLPendingParamVectors.

Definition fire f := String.eqb f "iota_rec_fire" || String.eqb f "iota_rec_fire2".
Definition spine f := fire f || String.eqb f "iota_rec_fam" ||
  String.eqb f "rec_fire_levels" || String.eqb f "slp_go".
Definition use o f := String.eqb o "slp_go" && String.eqb f "intern_param".
Definition input m f vs :=
  if fire f then Row m (localsInit vs 8)
  else if String.eqb f "iota_rec_fam" then Row m (localsInit vs 7)
  else if String.eqb f "rec_fire_levels" then V.Span m (localsInit vs 6) (localsInit vs 7)
  else if String.eqb f "slp_go" then V.Span m (localsInit vs 0) (localsInit vs 1)
  else True.
Definition target m o f vs :=
  input m f vs /\ (use o f = true -> Readable m (hd (W 0) vs)).
Fixpoint usual o c := match c with
  | Seq a b | Ite _ a b => usual o a && usual o b
  | While _ a => usual o a
  | Call _ f _ => negb (spine f || use o f)
  | _ => true
  end.
Fixpoint Scope m o (k:nat) (c:stmt) s {struct c} : Prop := match c with
  | Seq a b => Scope m o k a s /\ forall mid, Frame m (heap s) ->
      step P (exec P k) a s = Ok (Normal,mid) -> Scope m o k b mid
  | Ite _ a b => Scope m o k a s /\ Scope m o k b s
  | While _ a => forall j u, Scope m o j a u
  | Call _ f es => forall vs, evalArgs es s = Ok vs -> Frame m (heap s) -> target m o f vs
  | _ => True
  end.
Definition special f := spine f || String.eqb f "iota_rec_major".
Definition policy (p:program) := forallb
  (fun e => special (fst e) || usual (fst e) (body (snd e))) p.
Lemma checked : policy P = true.
Proof. vm_compute;reflexivity. Qed.
Lemma closed p : policy p = true -> forall o fd, lookup p o = Some fd ->
  special o = false -> usual o (body fd) = true.
Proof.
  induction p as [|[f d] rest IH];intros All o fd At Other; [discriminate|].
  cbn [policy forallb fst snd] in All. apply andb_true_iff in All as [Head Tail].
  cbn [lookup] in At. destruct (String.eqb o f) eqn:E.
  - apply String.eqb_eq in E. subst o. injection At as Same. subst fd.
    rewrite Other in Head. exact Head.
  - exact (IH Tail _ _ At Other).
Qed.
Lemma default_input m f vs : spine f = false -> input m f vs.
Proof.
  unfold spine,input. intro Good. repeat rewrite orb_false_iff in Good.
  destruct Good as [[[A B] C] D]. rewrite A,B,C,D. exact I.
Qed.
Lemma plain m o k c s : usual o c = true -> Scope m o k c s.
Proof.
  revert k s. induction c as
    [|x e|a j e|a j e|a IHa b IHb|test a IHa b IHb|test a IHa|
     |es|xs f args|e|g e|a tier j e|dest di src si n|dest di src si n|
     x src j e classes|a tier j e];
    intros k s Safe; cbn [usual] in Safe; cbn [Scope]; try exact I.
  - apply andb_true_iff in Safe as [A B].
    split; [exact (IHa _ _ A)|intros mid _ _; exact (IHb _ _ B)].
  - apply andb_true_iff in Safe as [A B]. exact (conj (IHa _ _ A) (IHb _ _ B)).
  - intros j u. exact (IHa _ _ Safe).
  - intros vs _ _. apply negb_true_iff in Safe. apply orb_false_iff in Safe as [Good No].
    split;[apply default_input;exact Good|intro H;congruence].
Qed.

Local Opaque AguaCheckerSourceProgram W U add run exec invoke ld64 X64Words.eqb.
Lemma skip_call m o k xs f es b s :
  usual o (Call xs f es) = true ->
  (forall t vs, Scope m o k b (setLocs (State t (locals s)) xs vs)) ->
  Scope m o k (Seq (Call xs f es) b) s.
Proof.
  intros Quiet Next. split;[apply plain;exact Quiet|]. intros mid _ Run.
  cbn [step] in Run. destruct (bind_ok Run) as [values [_ H]]. rewrite invoke_from_run in H.
  destruct (run P k f values (heap s)) as [[vs t]|err];[|discriminate].
  injection H as Last. subst mid. apply Next.
Qed.
Lemma assign m o k x e rest s :
  (forall v, Scope m o k rest (setLoc s x v)) ->
  Scope m o k (Seq (Assign x e) rest) s.
Proof.
  intro Next. split;[exact I|]. intros mid _ Run. cbn [step] in Run.
  destruct (bind_ok Run) as [v [_ Last]]. injection Last as Eq. subst mid. apply Next.
Qed.
Lemma stop m o k test e rest s :
  Scope m o k rest s ->
  Scope m o k (Seq (Ite test (Stop e) Skip) rest) s.
Proof.
  intro Next. split;[exact (conj I I)|]. intros mid _ Run.
  pose proof (AguaLPendingPinLevelPath.bypass _ _ _ _ _ Run eq_refl) as Back. now subst mid.
Qed.
Lemma guard m o k test es rest s :
  (evalC test s = Ok false -> Scope m o k rest s) ->
  Scope m o k (Seq (Ite test (Return es) Skip) rest) s.
Proof.
  intro Next. split;[exact (conj I I)|]. intros mid _ Run. cbn [step] in Run.
  destruct (evalC test s) as [[|]|err] eqn:Cond;cbn [bind] in Run;try discriminate.
  - destruct (bind_ok Run) as [vs [_ Impossible]]. discriminate Impossible.
  - injection Run as Eq. subst mid. exact (Next eq_refl).
Qed.
Lemma store m o k a i e rest s :
  (forall t, Scope m o k rest (State t (locals s))) ->
  Scope m o k (Seq (St64 a i e) rest) s.
Proof.
  intro Next. split;[exact I|]. intros mid _ Run. cbn [step] in Run.
  destruct (bind_ok Run) as [j [_ More]]. destruct (bind_ok More) as [v [_ Last]].
  destruct (bound j (words (heap s) (tier0 a)));[|discriminate].
  injection Last as Eq. subst mid. apply Next.
Qed.
End AguaLPendingParamSlpScope.
