(** Call arguments for the selected rule. The checker first reads an
    occupied environment row, then selects a rule, then reads its
    nonempty level vector. Adapted from AguaLPendingParamSlpScope. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLBceLoads AguaLArenaPromotionList
  AguaLPendingPersistentCode AguaLPendingLqPath AguaLPendingPinLevelPath
  AguaLPendingNameFrame AguaLPendingNameFields AguaLPendingTempRuleRows
  AguaLPendingTempSubPath AguaCheckerSourceProgram.
Import ListNotations X64Words X64CompilerBin AguaL AguaLBceLoads AguaLArenaPromotionList
  AguaLPendingPersistentCode AguaLPendingLqPath AguaLPendingNameFrame AguaLPendingNameFields.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingTempRuleScope.
Local Notation P := AguaCheckerSourceProgram.

Definition fire f := String.eqb f "iota_rec_fire" || String.eqb f "iota_rec_fire2".
Definition spine f := String.eqb f "iota_rec_major" || fire f ||
  String.eqb f "iota_rec_fam" || String.eqb f "rec_fire_levels".
Definition input m f vs :=
  if String.eqb f "iota_rec_major" then AguaLPendingTempRuleRows.Recursor m (localsInit vs 5)
  else if fire f then AguaLPendingTempRuleRows.Rule m (localsInit vs 9)
  else if String.eqb f "iota_rec_fam" then AguaLPendingTempRuleRows.Rule m (localsInit vs 8)
  else if String.eqb f "rec_fire_levels" then
    localsInit vs 0 <> W 0 -> localsInit vs 2 <> W 0 -> AguaLPendingTempSubPath.Env m (localsInit vs 1) (localsInit vs 2)
  else True.
Fixpoint usual c := match c with
  | Seq a b | Ite _ a b => usual a && usual b
  | While _ a => usual a
  | Call _ f _ => negb (spine f)
  | _ => true
  end.
Fixpoint Scope m (k:nat) (c:stmt) s {struct c} : Prop := match c with
  | Seq a b => Scope m k a s /\ forall mid, Frame m (heap s) ->
      step P (exec P k) a s = Ok (Normal,mid) -> Scope m k b mid
  | Ite _ a b => Scope m k a s /\ Scope m k b s
  | While _ a => forall j u, Scope m j a u
  | Call _ f es => forall vs, evalArgs es s = Ok vs -> Frame m (heap s) -> input m f vs
  | _ => True
  end.
Definition special f := spine f || String.eqb f "iota_rec_c".
Definition policy (p:program) := forallb
  (fun e => special (fst e) || usual (body (snd e))) p.
Lemma checked : policy P = true.
Proof. vm_compute;reflexivity. Qed.
Lemma closed p : policy p = true -> forall o fd, lookup p o = Some fd ->
  special o = false -> usual (body fd) = true.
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
Lemma plain m k c s : usual c = true -> Scope m k c s.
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
  - intros vs _ _. apply negb_true_iff in Safe. exact (default_input m f vs Safe).
Qed.

Local Opaque AguaCheckerSourceProgram W U add run exec invoke ld64 X64Words.eqb.
Lemma skip_call m k xs f es b s :
  usual (Call xs f es) = true ->
  (forall t vs, Scope m k b (setLocs (State t (locals s)) xs vs)) ->
  Scope m k (Seq (Call xs f es) b) s.
Proof.
  intros Quiet Next. split;[apply plain;exact Quiet|]. intros mid _ Run.
  cbn [step] in Run. destruct (bind_ok Run) as [values [_ H]]. rewrite invoke_from_run in H.
  destruct (run P k f values (heap s)) as [[vs t]|err];[|discriminate].
  injection H as Last. subst mid. apply Next.
Qed.
Lemma assign m k x e rest s :
  (forall v, Scope m k rest (setLoc s x v)) ->
  Scope m k (Seq (Assign x e) rest) s.
Proof.
  intro Next. split;[exact I|]. intros mid _ Run. cbn [step] in Run.
  destruct (bind_ok Run) as [v [_ Last]]. injection Last as Eq. subst mid. apply Next.
Qed.
Lemma guard m k test es rest s :
  (Frame m (heap s) -> evalC test s = Ok false -> Scope m k rest s) ->
  Scope m k (Seq (Ite test (Return es) Skip) rest) s.
Proof.
  intro Next. split;[exact (conj I I)|]. intros mid Keep Run. cbn [step] in Run.
  destruct (evalC test s) as [[|]|err] eqn:Cond;cbn [bind] in Run;try discriminate.
  - destruct (bind_ok Run) as [vs [_ Impossible]]. discriminate Impossible.
  - injection Run as Eq. subst mid. exact (Next Keep eq_refl).
Qed.
End AguaLPendingTempRuleScope.
Print Assumptions AguaLPendingTempRuleScope.checked AguaLPendingTempRuleScope.guard.
