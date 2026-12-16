(** A condition on the current command, closed under ordinary prefix
    steps. Only the six literal, level-list and string ROM routines create
    or transform a slice argument. A finite source check handles every
    other entry in the pin call graph. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat Arith.Wf_nat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaPool
  AguaLArenaPoolPrefix AguaLPendingGraphState AguaLPendingPinLiteral AguaLPendingLqPath AguaLPendingPinEffects
  AguaLPendingPinSlices
  AguaCheckerSourceProgram.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaPool
  AguaLArenaPoolPrefix AguaLPendingGraphState AguaLPendingPinLiteral AguaLPendingLqPath AguaLPendingPinEffects
  AguaLPendingPinSlices.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingPinScope.
Local Notation P := AguaCheckerSourceProgram.

Definition allowed f :=
  ordinary f || push f || existsb (String.eqb f) ["rom_lit";"rom_put";"stk_pool"].
Definition special f := existsb (String.eqb f)
  ["intern_lit";"intern_ls";"intern_nstr";"rom_lit";"rom_levels";"rom_name"].

Definition Storage m := PoolSmall m /\ 0 < Z.of_nat (List.length (words m (tier0 1))).
Definition Ready f m xs :=
  allowed f = true /\
  (Storage m ->
    if String.eqb f "intern_lit" || String.eqb f "intern_ls" then Slice m xs
    else if String.eqb f "intern_nstr" || String.eqb f "lit_push" || String.eqb f "ls_push"
      then Slice m (tl xs)
    else if String.eqb f "nstr_push" then Slice m (tl (tl xs))
    else True).
Definition ordinaryCall f := allowed f &&
  negb (String.eqb f "intern_lit" || String.eqb f "intern_ls" ||
    String.eqb f "intern_nstr" || String.eqb f "lit_push" ||
    String.eqb f "ls_push" || String.eqb f "nstr_push").
Lemma free f m xs : ordinaryCall f = true -> Ready f m xs.
Proof.
  unfold ordinaryCall,Ready. intros Yes. apply andb_true_iff in Yes as [A B].
  split; [exact A|]. intros _. apply negb_true_iff in B.
  repeat rewrite orb_false_iff in B.
  destruct B as [[[[[L Us] N] Ws] Ss] R]. rewrite L,Us,N,Ws,Ss,R. exact I.
Qed.

Fixpoint plain c := match c with
  | Seq a b | Ite _ a b => plain a && plain b
  | While _ a => plain a
  | Call _ f _ => ordinaryCall f
  | _ => true
  end.

Fixpoint Scope (k:nat) c (s : state) : Prop := match c with
  | Seq a b => Scope k a s /\ forall mid,
      step P (exec P k) a s = Ok (Normal,mid) -> Scope k b mid
  | Ite _ a b => Scope k a s /\ Scope k b s
  | While _ a => plain a = true
  | Call _ f args => forall xs, evalArgs args s = Ok xs -> Ready f (heap s) xs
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
  - intros values _. exact (free _ _ _ Safe).
Qed.

Definition checkAll (p:program) :=
  forallb (fun e => negb (allowed (fst e)) || special (fst e) || plain (body (snd e))) p.
Lemma verified : checkAll P = true.
Proof. vm_compute. reflexivity. Qed.
Lemma closed p : checkAll p = true -> forall owner fd,
  lookup p owner = Some fd -> allowed owner = true -> special owner = false ->
  plain (body fd) = true.
Proof.
  induction p as [|[key decl] rest IH]; intros Program owner fd Lookup Yes No; [discriminate|].
  cbn [checkAll forallb fst snd] in Program. apply andb_true_iff in Program as [Head Tail].
  cbn [lookup] in Lookup. destruct (String.eqb owner key) eqn:E.
  - apply String.eqb_eq in E. subst owner. injection Lookup as Same. subst fd.
    rewrite Yes,No in Head. exact Head.
  - exact (IH Tail owner fd Lookup Yes No).
Qed.

Local Opaque AguaCheckerSourceProgram.
Definition Bodies := forall f fd k m xs,
  Ready f m xs -> lookup P f = Some fd -> Scope k (body fd) (State m (localsInit xs)).
Definition AtFuel n c s := match n with O => True | Datatypes.S k => Scope k c s end.

Theorem restrict fuel initial owner n c s :
  Bodies -> site fuel initial owner n c s -> AtFuel n c s.
Proof.
  intros Support Path. unfold site in Path. induction Path as
    [fd Lookup|owner k a b s Path IH|owner k a b s mid Path IH Prefix
    |owner k test a b s value Path IH Guard|owner k test a s Path IH Guard
    |owner k test a s mid Path IH Guard Body
    |owner k outputs f args s values fd Path IH Args Lookup].
  - destruct fuel as [|k]; [exact I|].
    assert (Start : Ready "intern_all_pins" initial []).
    { split; [reflexivity|intros _; exact I]. }
    exact (Support "intern_all_pins" fd k initial [] Start Lookup).
  - exact (proj1 IH).
  - exact (proj2 IH mid Prefix).
  - destruct value; [exact (proj1 IH)|exact (proj2 IH)].
  - exact (usual k a s IH).
  - destruct k; [exact I|exact IH].
  - destruct k as [|j]; [exact I|].
    exact (Support f fd j (heap s) values (IH values Args) Lookup).
Qed.

Theorem reached fuel initial owner k outputs f args s values :
  Bodies -> site fuel initial owner (Datatypes.S k) (Call outputs f args) s ->
  evalArgs args s = Ok values -> Ready f (heap s) values.
Proof.
  intros Support Path Args. exact (restrict _ _ _ _ _ _ Support Path values Args).
Qed.

End AguaLPendingPinScope.
Print Assumptions AguaLPendingPinScope.free
  AguaLPendingPinScope.usual
  AguaLPendingPinScope.verified
  AguaLPendingPinScope.closed
  AguaLPendingPinScope.restrict
  AguaLPendingPinScope.reached.
