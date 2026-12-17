(** The lookup scans the actual packed tier/index vector. Only successful
    loads within the supplied vector need to carry low level handles. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads
  AguaLReadOnlyCalls AguaLPendingParamVectors AguaLPendingExprRows
  AguaLPendingPinReadLevel AguaLPendingTempHandles
  AguaCheckerSourcePart029 AguaCheckerSourceProgram.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads
  AguaLReadOnlyCalls AguaLPendingTempHandles.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingTempLookup.
Local Notation P := AguaCheckerSourceProgram.
Module E := AguaLPendingExprRows.
Module D := AguaLPendingPinReadLevel.
Module V := AguaLPendingParamVectors.

Definition cell m p :=
  ld64 m (tierA 0 (evalBin BShr p (W 40))) (evalBin BAnd p (W 1099511627775)).
Definition Span m base count :=
  forall j n, 0 <= j < U count ->
    cell m (add base (W j)) = Ok n -> Low n.
Definition reader := String.eqb "lp_lookup".
Lemma closed : ReadOnlyClosed reader P.
Proof. apply read_only_program_closed. vm_compute. reflexivity. Qed.
Lemma code : lookup P "lp_lookup" = Some AguaCheckerSourceFn0945.
Proof. reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram exec invoke W U add sub ld64 X64Words.eqb.
Lemma head m base count n :
  Span m base count -> count <> W 0 -> cell m base = Ok n -> Low n.
Proof.
  intros Vector Nonzero Load. apply (Vector 0 n);[|now rewrite add_zero].
  pose proof (U_range count). assert (U count <> 0).
  { intro Eq. apply Nonzero. apply U_injective. now rewrite V.zero. } lia.
Qed.
Lemma tail m base count :
  Span m base count -> count <> W 0 -> Span m (add base (W 1)) (sub count (W 1)).
Proof.
  intros Vector Nonzero j n Index Load.
  pose proof (U_range count). assert (U count <> 0).
  { intro Eq. apply Nonzero. apply U_injective. now rewrite V.zero. }
  rewrite sub_unsigned,V.one,Z.mod_small in Index by lia.
  apply (Vector (1+j) n);[lia|].
  rewrite add_assoc in Load. assert (add (W 1) (W j) = W (1+j)) as Inc.
  { apply U_injective. rewrite add_unsigned,V.one,!U_W,(Z.mod_small j wordModulus) by lia. reflexivity. }
  now rewrite Inc in Load.
Qed.
Definition Read k := forall xs s vs t,
  Span (heap s) (localsInit xs 2) (localsInit xs 3) ->
  invoke P (exec P k) "lp_lookup" xs s = Ok (vs,t) -> Low (hd (W 0) (tl vs)).
Lemma body_read k s r t :
  Read k -> Span (heap s) (locals s 2) (locals s 3) ->
  step P (exec P k) (body AguaCheckerSourceFn0945) s = Ok (r,t) ->
  Low (hd (W 0) (tl (retVal r))).
Proof.
  intros IH Vector Run. cbn [body AguaCheckerSourceFn0945] in Run.
  destruct (E.choose _ _ _ _ _ _ _ Run eq_refl) as [[_ Empty]|[More Rest]].
  { cbn [step evalArgs evalE bind] in Empty. injection Empty as Flag Last. subst r. exact zero. }
  assert (Nonzero : locals s 3 <> W 0).
  { cbn [evalC evalCmp evalE bind] in More.
    destruct (X64Words.eqb (locals s 1) (W 0));cbn [bind] in More;[discriminate|].
    injection More as N. exact (proj1 (X64Words.eqb_false _ _) N). }
  destruct (E.choose _ _ _ _ _ _ _ Rest eq_refl) as [[_ Hit]|[_ Next]].
  { cbn [step evalArgs evalE bind] in Hit.
    destruct (ld64 (heap s) (tierA 0 (evalBin BShr (locals s 2) (W 40)))
      (evalBin BAnd (locals s 2) (W 1099511627775))) as [v|e] eqn:Load;
      cbn [bind] in Hit;[|discriminate].
    injection Hit as Flag Last. subst r. exact (head _ _ _ _ Vector Nonzero Load). }
  destruct (D.after _ _ _ _ _ _ _ _ Next) as (mid & Recur & End).
  destruct (D.called _ _ _ _ _ _ Recur) as (xs & vs & u & Eval & Call & Last).
  cbn [evalArgs evalE bind] in Eval. injection Eval as Args. subst xs mid.
  cbn [step evalArgs evalE bind] in End. injection End as Flag Final. subst r.
  refine (IH _ _ _ _ _ Call). exact (tail _ _ _ Vector Nonzero).
Qed.
Theorem read k : Read k.
Proof.
  induction k as [|k IH]; intros xs s vs t Vector Run;
    destruct (@invoke_body _ _ _ _ _ _ _ _ code Run) as (r & u & Body & Values & Last).
  - rewrite exec_zero in Body. discriminate Body.
  - rewrite exec_unroll in Body. subst vs.
    exact (body_read k (State (heap s) (localsInit xs)) _ _ IH Vector Body).
Qed.
Theorem call k xs s vs t :
  Span (heap s) (localsInit xs 2) (localsInit xs 3) ->
  invoke P (exec P k) "lp_lookup" xs s = Ok (vs,t) ->
  t = s /\ Low (hd (W 0) (tl vs)).
Proof.
  intros Vector Run. exact (conj (read_only_call reader P k "lp_lookup" xs s vs t closed eq_refl Run)
    (read k xs s vs t Vector Run)).
Qed.
End AguaLPendingTempLookup.
Print Assumptions AguaLPendingTempLookup.call.
