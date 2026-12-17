(** A successful call to any division primitive receives its high
    pointer in argument zero. The relevant local remains unchanged
    through both loops in nat_divmod and the body of div_step. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLBceLoads
  AguaLBce AguaLBceFacts AguaLBcePostContract AguaLBcePost AguaLArenaPool
  AguaLPendingSliceCopies AguaLPendingTempListAfterTagged
  AguaCheckerSourceProgram.
Import ListNotations X64Words X64CompilerBin AguaL AguaLBceLoads
  AguaLBceFacts AguaLBcePostContract AguaLBcePost AguaLArenaPool
  AguaLPendingSliceCopies.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingTempListAfterDivFlow.
Local Notation P := AguaCheckerSourceProgram.
Definition worker f := existsb (String.eqb f) ["div_add";"div_shl1";"div_sub"].
Definition watch f := String.eqb f "div_step" || worker f.
Definition special f := String.eqb f "nat_divmod" || String.eqb f "div_step".
Definition starts (j:nat) es := match es with Var x :: _ => Nat.eqb j x | _ => false end.
Fixpoint passes (test:list expr -> bool) c := match c with
  | Seq a b | Ite _ a b => passes test a && passes test b
  | While _ a => passes test a
  | Call _ f args => negb (watch f) || test args
  | _ => true
  end.
Definition quiet := passes (fun _ => false).
Definition check (p:program) := forallb (fun e => special (fst e) || quiet (body (snd e))) p.
Lemma checked : check P = true.
Proof. vm_compute. reflexivity. Qed.
Lemma closed p : check p = true -> forall f fd, lookup p f = Some fd ->
  special f || quiet (body fd) = true.
Proof.
  induction p as [|[key decl] rest IH];intros Program owner fd Lookup;[discriminate|].
  cbn [check forallb fst snd] in Program. apply andb_true_iff in Program as [Head Tail].
  cbn [lookup] in Lookup. destruct (String.eqb owner key) eqn:H.
  - apply String.eqb_eq in H. subst owner. injection Lookup as Same. subst fd. exact Head.
  - exact (IH Tail _ _ Lookup).
Qed.
Local Opaque AguaCheckerSourceProgram W U exec invoke poolTier.
Definition Held j c s :=
  passes (starts j) c = true /\ unwritten j c = true /\ poolTier (locals s j) = W 1.
Lemma keep k j c s t : Held j c s ->
  step P (exec P k) c s = Ok (Normal,t) -> poolTier (locals t j) = W 1.
Proof.
  intros [_ [No Before]] Run.
  pose proof (@fsound_stepExec P k c s AguaLBce.empty Normal t Run (holds_empty s)) as Post.
  rewrite (post_locals Post j (AguaLPendingSliceCopies.outside _ _ No)). exact Before.
Qed.
Fixpoint Scope k c s {struct c} : Prop := match c with
  | Seq a b => Scope k a s /\ forall t,
      step P (exec P (Nat.pred k)) a s = Ok (Normal,t) -> Scope k b t
  | Ite _ a b => Scope k a s /\ Scope k b s
  | While _ a => quiet a = true \/ exists j, Held j a s
  | Call _ f args => watch f = true -> forall vs,
      evalArgs args s = Ok vs -> poolTier (localsInit vs 0) = W 1
  | _ => True
  end.
Lemma silent k c s : quiet c = true -> Scope k c s.
Proof.
  revert s. induction c as
    [|x e|a i e|a i e|a IHa b IHb|cond a IHa b IHb|cond a IH|
    |es|ys f args|e|g e|a t i e|d i src r n|d i src r n|x src i e classes|a t i e];
    intros s Good;cbn [quiet passes] in Good;cbn [Scope];try exact I.
  - apply andb_true_iff in Good as [A B]. split;[exact (IHa s A)|intros;apply IHb;exact B].
  - apply andb_true_iff in Good as [A B]. exact (conj (IHa s A) (IHb s B)).
  - left. exact Good.
  - intro Watched. rewrite Watched in Good. discriminate Good.
Qed.
Lemma active k j c s : Held j c s -> Scope k c s.
Proof.
  revert s. induction c as
    [|x e|a i e|a i e|a IHa b IHb|cond a IHa b IHb|cond a IH|
    |es|ys f args|e|g e|a t i e|d i src r n|d i src r n|x src i e classes|a t i e];
    intros s [Uses [No Before]];cbn [passes] in Uses;cbn [Scope];try exact I.
  - apply andb_true_iff in Uses as [A B].
    destruct (AguaLPendingTempListAfterTagged.separate j a b No) as [NA NB].
    assert (First : Held j a s) by exact (conj A (conj NA Before)).
    split;[exact (IHa s First)|]. intros t Run.
    exact (IHb t (conj B (conj NB (keep _ _ _ _ _ First Run)))).
  - apply andb_true_iff in Uses as [A B].
    destruct (AguaLPendingTempListAfterTagged.separate j a b No) as [NA NB].
    exact (conj (IHa s (conj A (conj NA Before))) (IHb s (conj B (conj NB Before)))).
  - right. exists j. exact (conj Uses (conj No Before)).
  - intros Watched vs Eval. rewrite Watched in Uses.
    destruct args as [|e args];[discriminate Uses|]. destruct e;try discriminate Uses.
    cbn [negb orb starts] in Uses. apply Nat.eqb_eq in Uses. subst j.
    cbn [evalArgs evalE bind] in Eval. destruct (bind_ok Eval) as [tail [_ Done]].
    injection Done as Eq. subst vs. exact Before.
Qed.
End AguaLPendingTempListAfterDivFlow.
Print Assumptions AguaLPendingTempListAfterDivFlow.checked
  AguaLPendingTempListAfterDivFlow.silent AguaLPendingTempListAfterDivFlow.active.
