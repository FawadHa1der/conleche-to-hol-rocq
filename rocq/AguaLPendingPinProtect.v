(** Only Normal continuations must preserve the incoming slice. Calls
    to a writer just before Return never have such a continuation. Hash
    probes and the nested equality scans are checked read-only. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat Arith.Wf_nat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaPool
  AguaLArenaPoolPrefix AguaLPendingGraphState AguaLPendingPinLiteral AguaLPendingLqPath AguaLPendingPinEffects
  AguaLPendingPinSlices AguaLPendingPinScope AguaLReadOnlyCalls
  AguaCheckerSourceProgram.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaPool
  AguaLArenaPoolPrefix AguaLPendingGraphState AguaLPendingPinLiteral AguaLPendingLqPath AguaLPendingPinEffects
  AguaLPendingPinSlices AguaLPendingPinScope AguaLReadOnlyCalls.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingPinProtect.
Local Notation P := AguaCheckerSourceProgram.

Definition readers f := existsb (String.eqb f)
  ["lit_hash";"lit_find";"ls_find";"nstr_find";"limbs_eq";"lit_match";"ls_match";"nstr_match"].
Lemma immutable : ReadOnlyClosed readers P.
Proof. apply read_only_program_closed. vm_compute. reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram invoke exec W U add.
Definition Stable a b (s t:state) :=
  heap t = heap s /\ locals t a = locals s a /\ locals t b = locals s b.
Lemma stable_refl a b s : Stable a b s s.
Proof. repeat split; reflexivity. Qed.
Lemma stable_trans a b s t u : Stable a b s t -> Stable a b t u -> Stable a b s u.
Proof. intros [A [B C]] [D [E F]]. split; [exact (eq_trans D A)|].
  exact (conj (eq_trans E B) (eq_trans F C)). Qed.

Definition outside a b x := negb (Nat.eqb a x || Nat.eqb b x).
Definition returns c := match c with Return _ | Stop _ => true | _ => false end.
Fixpoint guarded a b c := match c with
  | Skip | Return _ | Stop _ => true
  | Assign x _ => outside a b x
  | Call outputs f _ => readers f && forallb (outside a b) outputs
  | Seq l r => returns r || (guarded a b l && guarded a b r)
  | Ite _ l r => guarded a b l && guarded a b r
  | _ => false
  end.
Lemma apart a b x : outside a b x = true -> a <> x /\ b <> x.
Proof.
  unfold outside. rewrite negb_true_iff,orb_false_iff,!Nat.eqb_neq. exact (fun H => H).
Qed.
Lemma does_not_exit c k s t :
  returns c = true -> step P (exec P k) c s = Ok (Normal,t) -> False.
Proof.
  destruct c; intro Ends; try discriminate Ends; cbn [step]; intro Run;
    destruct (bind_ok Run) as [value [_ Bad]]; discriminate.
Qed.
Lemma exact_frame a b k c s t :
  guarded a b c = true -> step P (exec P k) c s = Ok (Normal,t) -> Stable a b s t.
Proof.
  revert s t. induction c as
    [|x e|u j e|u j e|l IHl h IHh|test l IHl h IHh|test l IHl|
     |es|xs f args|e|g e|u tier j e|dest di src si n|dest di src si n|
     x src j e classes|u tier j e];
    intros s t Safe Run; cbn [guarded] in Safe; try discriminate Safe; cbn [step] in Run.
  - injection Run as Eq. subst t. apply stable_refl.
  - destruct (bind_ok Run) as [v [_ Done]]. injection Done as Eq. subst t.
    destruct (apart _ _ _ Safe) as [A B]. unfold Stable. cbn [setLoc heap locals].
    rewrite (proj2 (Nat.eqb_neq _ _) A),(proj2 (Nat.eqb_neq _ _) B). repeat split.
  - destruct (bind_ok Run) as [[r mid] [First Next]]. destruct r; [|discriminate|discriminate].
    apply orb_true_iff in Safe as [No|Both].
    + exact (False_rect _ (does_not_exit _ _ _ _ No Next)).
    + apply andb_true_iff in Both as [L R].
      exact (stable_trans _ _ _ _ _ (IHl _ _ L First) (IHh _ _ R Next)).
  - apply andb_true_iff in Safe as [L R].
    destruct (bind_ok Run) as [decision [_ Next]]. destruct decision.
    + exact (IHl _ _ L Next).
    + exact (IHh _ _ R Next).
  - destruct (bind_ok Run) as [vs [_ Bad]]. discriminate.
  - apply andb_true_iff in Safe as [Read Writes].
    destruct (bind_ok Run) as [vs [_ Rest]].
    destruct (bind_ok Rest) as [[answers mid] [Call Done]].
    pose proof (read_only_call _ _ _ _ _ _ _ _ immutable Read Call) as Same. subst mid.
    injection Done as Eq. subst t. split; [apply setLocs_heap|].
    rewrite forallb_forall in Writes. split; apply setLocs_out; intro At.
    + exact (proj1 (apart _ _ _ (Writes a At)) eq_refl).
    + exact (proj2 (apart _ _ _ (Writes b At)) eq_refl).
  - destruct (bind_ok Run) as [v [_ Bad]]. discriminate.
Qed.

Definition Carries a b s := Storage (heap s) ->
  U (locals s a) + U (locals s b) <= U (poolTop (heap s)).
Lemma transfer a b k c s t :
  guarded a b c = true -> step P (exec P k) c s = Ok (Normal,t) ->
  Carries a b s -> Carries a b t.
Proof.
  intros Safe Run. destruct (exact_frame _ _ _ _ _ _ Safe Run) as [Heap [A B]].
  unfold Carries. rewrite Heap,A,B. exact (fun H => H).
Qed.

End AguaLPendingPinProtect.
Print Assumptions AguaLPendingPinProtect.immutable
  AguaLPendingPinProtect.exact_frame
  AguaLPendingPinProtect.transfer.
