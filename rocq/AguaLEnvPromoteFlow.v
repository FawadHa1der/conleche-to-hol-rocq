(** Directly check the generated bodies of the recursive promotion drivers.
    They can change the CI pointer table, call one another, or invoke a
    separately proved callee at its checked arity. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLBceLoads AguaLBceState AguaLInlineBody
  AguaLEnvPromoteKeep AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLBceLoads AguaLBceState AguaLEnvPromoteKeep.
Open Scope string_scope.
Unset Implicit Arguments.
Module AguaLEnvPromoteFlow.

Fixpoint fits (calls : string -> nat -> bool) c :=
  match c with
  | Skip | Assign _ _ | Return _ | Stop _ => true
  | St64 a _ _ => Nat.eqb a 135
  | Seq x y | Ite _ x y => fits calls x && fits calls y
  | Call _ name args => calls name (List.length args)
  | _ => false
  end.
Definition admissible (selected : string -> bool) (other : string -> nat -> bool) name n :=
  selected name || other name n.
Definition check (selected : string -> bool) other (p : program) :=
  forallb (fun entry => negb (selected (fst entry)) ||
    fits (admissible selected other) (body (snd entry))) p.

Lemma checked selected other p :
  check selected other p = true ->
  forall name fd, selected name = true -> lookup p name = Some fd ->
  fits (admissible selected other) (body fd) = true.
Proof.
  induction p as [|[key entry] rest IH]; intros Program name fd Allowed Lookup; [discriminate|].
  cbn [check forallb fst snd] in Program. apply andb_true_iff in Program as [Head Tail].
  cbn [lookup] in Lookup. destruct (String.eqb name key) eqn:Equal.
  - apply String.eqb_eq in Equal. subst name. injection Lookup as Same. subst fd.
    rewrite Allowed in Head. exact Head.
  - exact (IH Tail name fd Allowed Lookup).
Qed.

Definition Handles p fuel (calls : string -> nat -> bool) :=
  forall old name args s values t, calls name (List.length args) = true -> Keep old (heap s) ->
  invoke p (exec p fuel) name args s = Ok (values,t) -> Keep old (heap t).

Lemma step_keep p fuel calls :
  Handles p fuel calls -> forall old c s r t, fits calls c = true -> Keep old (heap s) ->
  step p (exec p fuel) c s = Ok (r,t) -> Keep old (heap t).
Proof.
  intros Handle old c.
  induction c as [|x e|a i e|a i e|c IHc d IHd|b c IHc d IHd|b c IHc|
    |es|xs f args|e|g e|a tier i e|dest di source si n|dest di source si n|
    x source i e classes|a tier i e];
    intros s r t Safe Prior Run; cbn [fits] in Safe; try discriminate Safe; cbn [step] in Run.
  - inversion Run; subst; exact Prior.
  - destruct (bind_ok Run) as [v [Value Result]]. inversion Result; subst; exact Prior.
  - apply Nat.eqb_eq in Safe. subst a.
    destruct (bind_ok Run) as [j [Index Rest]]. destruct (bind_ok Rest) as [v [Value Result]].
    destruct (bound j (words (heap s) (tier0 135))); [|discriminate].
    inversion Result; subst; exact Prior.
  - apply andb_true_iff in Safe as [C D]. destruct (bind_ok Run) as [[sig mid] [First Rest]].
    pose proof (IHc _ _ _ C Prior First) as Next. destruct sig.
    + exact (IHd _ _ _ D Next Rest).
    + inversion Rest; subst; exact Next.
    + inversion Rest; subst; exact Next.
  - apply andb_true_iff in Safe as [C D]. destruct (bind_ok Run) as [value [Condition Branch]].
    destruct value; [exact (IHc _ _ _ C Prior Branch)|exact (IHd _ _ _ D Prior Branch)].
  - destruct (bind_ok Run) as [vs [Values Result]]. inversion Result; subst; exact Prior.
  - destruct (bind_ok Run) as [vs [Args Rest]]. destruct (bind_ok Rest) as [[rs mid] [Call Result]].
    inversion Result; subst. rewrite setLocs_heap.
    rewrite <- (@AguaLInlineBody.eval_args_length args s vs Args) in Safe.
    exact (Handle _ _ _ _ _ _ Safe Prior Call).
  - destruct (bind_ok Run) as [v [Value Impossible]]. discriminate.
Qed.

Theorem walks selected other p :
  check selected other p = true ->
  (forall fuel, Handles p fuel other) ->
  forall old fuel name args s values t, selected name = true -> Keep old (heap s) ->
  invoke p (exec p fuel) name args s = Ok (values,t) -> Keep old (heap t).
Proof.
  intros Closed External old fuel. revert old.
  induction fuel as [|fuel IH]; intros old name args s values t Member Prior Call;
    unfold invoke in Call; destruct (lookup p name) as [fd|] eqn:Lookup; try discriminate.
  destruct (bind_ok Call) as [[sig u] [Body Result]]. inversion Result; subst.
  assert (Handler : Handles p fuel (admissible selected other)).
  { intros prefix f xs l outs final Accept Before Run.
    apply orb_true_iff in Accept as [InGroup|Else].
    - exact (IH _ _ _ _ _ _ InGroup Before Run).
    - exact (External _ _ _ _ _ _ _ Else Before Run). }
  exact (step_keep p fuel _ Handler old _ (State (heap s) (localsInit args)) sig u
    (checked _ _ _ Closed _ _ Member Lookup) Prior Body).
Qed.

Definition parts name := existsb (String.eqb name)
  ["ps_at";"proj_a";"proj_b";"caps_parts";"promote_fire"].
Definition part_call name n := stable name || (String.eqb name "promote_slice" && Nat.eqb n 4).
Lemma parts_checked : check parts part_call AguaCheckerSourceProgram = true.
Proof. vm_compute; reflexivity. Qed.

Local Opaque AguaCheckerSourceProgram exec invoke.
Lemma part_handles fuel : Handles AguaCheckerSourceProgram fuel part_call.
Proof.
  intros old name args s values t Accept Prior Run.
  apply orb_true_iff in Accept as [Stable|Slice].
  - exact (preserved _ _ _ _ _ _ _ Stable Prior Run).
  - apply andb_true_iff in Slice as [Name Size]. apply String.eqb_eq in Name. subst name.
    destruct args as [|tag [|f [|o [|len [|x xs]]]]]; try discriminate Size.
    exact (slice _ _ _ _ _ _ _ _ _ Prior Run).
Qed.

Theorem part old fuel name args s values t :
  parts name = true -> Keep old (heap s) ->
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel)
    name args s = Ok (values,t) -> Keep old (heap t).
Proof. exact (walks _ _ _ parts_checked part_handles old fuel name args s values t). Qed.

Lemma fire old fuel f p s values t :
  Keep old (heap s) ->
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel)
    "promote_fire" [f;p] s = Ok (values,t) -> Keep old (heap t).
Proof. exact (part old fuel "promote_fire" [f;p] s values t eq_refl). Qed.

End AguaLEnvPromoteFlow.
