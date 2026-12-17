(** Every nonempty ls_put or pre_ls_put reply comes directly from
    a cursor publication. The alternate return is an empty pair.
    In particular this covers early returns from inside the loop. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads
  AguaLArenaMemory AguaLArenaPool AguaLArenaWriteRecordValue
  AguaLPendingTempListAfterListStores AguaCheckerSourceProgram
  AguaCheckerSourcePart029 AguaCheckerSourcePart055.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads
  AguaLArenaMemory AguaLArenaPool AguaLArenaWriteRecordValue.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingTempListAfterPublishParse.
Local Notation P := AguaCheckerSourceProgram.
Definition atomic c := match c with
  | While _ _ | Seq _ _ | Ite _ _ _ | Return _ => false
  | _ => true
  end.
Inductive Certified : stmt -> Prop :=
  | Publish : Certified (Seq
      (St64 1 (Const (W 0)) (Binary BAdd (Var 2) (Var 3))) (Return [Var 2;Var 3]))
  | Empty : Certified (Return [Const (W 0);Const (W 0)])
  | Pair a b : Certified a -> Certified b -> Certified (Seq a b)
  | Choice test a b : Certified a -> Certified b -> Certified (Ite test a b)
  | Loop test a : Certified a -> Certified (While test a)
  | Atom c : atomic c = true -> Certified c.
Local Ltac certify :=
  repeat first [apply Publish|apply Empty|apply Pair|apply Choice|apply Loop|apply Atom;reflexivity].
Lemma code f fd : AguaLPendingTempListAfterListStores.parser f -> lookup P f = Some fd ->
  Certified (body fd).
Proof.
  intros [->| ->] Lookup.
  - change (Some AguaCheckerSourceFn0959 = Some fd) in Lookup. injection Lookup as Eq. subst fd.
    cbn [body AguaCheckerSourceFn0959]. certify.
  - change (Some AguaCheckerSourceFn1771 = Some fd) in Lookup. injection Lookup as Eq. subst fd.
    cbn [body AguaCheckerSourceFn1771]. certify.
Qed.
Local Opaque AguaCheckerSourceProgram W U exec add set64 bound.
Definition Result vs m := hd (W 0) (tl vs) <> W 0 ->
  poolTop m = add (hd (W 0) vs) (hd (W 0) (tl vs)).
Definition Sound (run : stmt -> state -> result (signal * state)) c :=
  forall s vs t, run c s = Ok (Returned vs,t) -> Result vs (heap t).
Local Ltac ordinary Run :=
  repeat lazymatch type of Run with
  | bind _ _ = _ =>
      let Next := fresh "Next" in
      destruct (bind_ok Run) as [? [_ Next]];clear Run;rename Next into Run;cbn [bind] in Run
  | (if ?test then _ else _) = _ => destruct test
  end;discriminate Run.
Lemma atom k c : atomic c = true -> Sound (step P (exec P k)) c.
Proof.
  destruct c as [|x e|a i e|a i e|a b|test a b|test a|
    |es|ys f args|e|g e|a tier i e|d i src r n|d i src r n|x src i e classes|a tier i e];
    intros Check s vs t Run;cbn [atomic] in Check;try discriminate Check;
    cbn [step] in Run;try solve [ordinary Run].
  destruct (bind_ok Run) as [values [_ Rest]].
  destruct (bind_ok Rest) as [[out mid] [_ Done]]. discriminate.
Qed.
Lemma next k : (forall c, Certified c -> Sound (exec P k) c) ->
  forall c, Certified c -> Sound (step P (exec P k)) c.
Proof.
  intros Rec c Cert. induction Cert as
    [| |a b Left IHa Right IHb|test a b Left IHa Right IHb|test a Inner IH|c Leaf].
  - intros s vs t Run. cbn [step evalArgs evalE bind] in Run.
    destruct (bound (W 0) (words (heap s) (tier0 1))) eqn:Slot;[|discriminate].
    cbn [bind step evalArgs evalE setHeap locals] in Run.
    injection Run as Reply Final. subst vs t. intros _.
    exact (read_word_here _ _ _ (add (locals s 2) (locals s 3)) Slot).
  - intros s vs t Run. cbn [step evalArgs evalE bind] in Run.
    injection Run as Reply Final. subst vs. intro Nonempty. exact (False_rect _ (Nonempty eq_refl)).
  - intros s vs t Run. cbn [step] in Run.
    destruct (bind_ok Run) as [[sig mid] [One Two]]. destruct sig.
    + exact (IHb mid vs t Two).
    + discriminate.
    + injection Two as Eq End. subst. exact (IHa _ _ _ One).
  - intros s vs t Run. cbn [step] in Run.
    destruct (bind_ok Run) as [v [_ Branch]]. destruct v.
    + exact (IHa _ _ _ Branch).
    + exact (IHb _ _ _ Branch).
  - intros s vs t Run. cbn [step] in Run.
    destruct (bind_ok Run) as [v [_ After]]. destruct v;[|discriminate].
    destruct (bind_ok After) as [[sig mid] [Body Tail]]. destruct sig.
    + exact (Rec _ (Loop _ _ Inner) mid vs t Tail).
    + discriminate.
    + injection Tail as Eq End. subst. exact (IH _ _ _ Body).
  - exact (atom _ _ Leaf).
Qed.
Theorem sound k : forall c, Certified c -> Sound (exec P k) c.
Proof.
  induction k as [|k IH]; intros c Cert s vs t Run.
  - rewrite exec_zero in Run. discriminate.
  - rewrite exec_unroll in Run. exact (next k IH c Cert s vs t Run).
Qed.
Theorem parse k f args s vs t : AguaLPendingTempListAfterListStores.parser f ->
  invoke P (exec P k) f args s = Ok (vs,t) -> Result vs (heap t).
Proof.
  intros Parser Run. unfold invoke in Run. destruct (lookup P f) as [fd|] eqn:Lookup;[|discriminate].
  destruct (bind_ok Run) as [[flag last] [Body Done]]. injection Done as Values Final. subst vs t.
  destruct flag.
  - intro Nonempty. exact (False_rect _ (Nonempty eq_refl)).
  - intro Nonempty. exact (False_rect _ (Nonempty eq_refl)).
  - exact (sound k _ (code _ _ Parser Lookup) _ _ _ Body).
Qed.
End AguaLPendingTempListAfterPublishParse.
Print Assumptions AguaLPendingTempListAfterPublishParse.code
  AguaLPendingTempListAfterPublishParse.sound AguaLPendingTempListAfterPublishParse.parse.
