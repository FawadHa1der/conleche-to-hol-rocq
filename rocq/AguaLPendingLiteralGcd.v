(** A gcd_step with a nonzero first width replaces the first pair by a
    newly bounded remainder. The second pair remembers the former first.
    A zero first width returns the second input directly. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLArenaPool
  AguaLArenaPromotionList AguaLPendingScratchPool AguaLPendingHighRows
  AguaCheckerSourceProgram AguaLEnvPromoteCv AguaLPendingPoolDiv AguaLPendingTailDiv
  AguaLPendingLiteralDiv AguaCheckerSourcePart018 AguaCheckerSourcePart033.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLArenaPool
  AguaLArenaPromotionList AguaLPendingScratchPool AguaLPendingHighRows.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingLiteralGcd.
Local Notation P := AguaCheckerSourceProgram.

Definition next :=
  Seq (Call [4%nat;5%nat;6%nat;7%nat] "nat_divmod" [Var 2;Var 3;Var 0;Var 1])
    (Return [Var 6;Var 7;Var 0;Var 1]).
Definition bodyStep := Call [0%nat;1%nat;2%nat;3%nat] "gcd_step" [Var 0;Var 1;Var 2;Var 3].
Definition rounds := While (Compare Ne (Var 1) (Const (W 0))) bodyStep.
Lemma step_code : lookup P "gcd_step" = Some (FunDecl 4 8 next).
Proof. reflexivity. Qed.
Lemma code : lookup P "nat_gcd" = Some (FunDecl 4 4 (Seq rounds (Return [Var 2;Var 3]))).
Proof. reflexivity. Qed.

Definition Pick m a b c d :=
  if X64Words.eqb b (W 0) then Inside m c d else Inside m a b.
Definition Good s :=
  Upper (heap s) /\ High (heap s) /\
  Pick (heap s) (locals s 0) (locals s 1) (locals s 2) (locals s 3).

Local Opaque AguaCheckerSourceProgram exec invoke run W U X64Words.eqb.
Local Ltac reduce H :=
  cbn [step evalC evalCmp evalE evalArgs bind heap locals localsInit nth
    setHeap setLocs setLoc Nat.eqb hd tl negb] in H.
Lemma progress k a b c d m vs t :
  run P k "gcd_step" [a;b;c;d] m = Ok (vs,t) ->
  Upper m -> High m -> X64Words.eqb b (W 0) = false -> Inside m a b ->
  Upper t /\ High t /\
  Pick t (hd (W 0) vs) (hd (W 0) (tl vs))
    (hd (W 0) (tl (tl vs))) (hd (W 0) (tl (tl (tl vs)))).
Proof.
  intros Call Small Hot Nonzero Fit.
  destruct (@invoke_body _ _ _ _ _ _ _ _ step_code (AguaLEnvPromoteCv.from_run _ _ _ _ _ _ Call))
    as (sig & u & Body & Values & Last).
  destruct k as [|j]; [rewrite exec_zero in Body; discriminate|].
  injection Last as Same. subst t vs. rewrite exec_unroll in Body.
  cbn [body] in Body. unfold next in Body. reduce Body. rewrite invoke_from_run in Body. reduce Body.
  destruct (run P j "nat_divmod" [c;d;a;b] m) as [[ws out]|err] eqn:Division;
    reduce Body;[|discriminate].
  injection Body as Signal End. subst sig u.
  destruct (AguaLPendingPoolDiv.divmod _ _ _ _ _ _ _ _ Division Small Hot) as [Size [High1 _]].
  pose proof (AguaLPendingTailDiv.divmod _ _ _ _ _ _ _ _ Division Small Hot) as Grow.
  destruct (AguaLPendingLiteralDiv.divmod _ _ _ _ _ _ _ _ Division Small Hot) as [_ Rem].
  split;[exact Size|]. split;[exact High1|].
  change (Pick out (hd (W 0) (tl (tl ws))) (hd (W 0) (tl (tl (tl ws)))) a b).
  unfold Pick. destruct (X64Words.eqb (hd (W 0) (tl (tl (tl ws)))) (W 0)).
  - exact (fun Positive => Z.le_trans _ _ _ (Fit Positive) Grow).
  - apply Rem. intro Eq. subst b. rewrite X64Words.eqb_refl in Nonzero. discriminate.
Qed.

Lemma round_step k s sig t :
  step P (exec P k) bodyStep s = Ok (sig,t) -> Good s ->
  X64Words.eqb (locals s 1) (W 0) = false -> sig = Normal /\ Good t.
Proof.
  intros Run [Small [Hot Chosen]] Nonzero.
  unfold Pick in Chosen. rewrite Nonzero in Chosen.
  unfold bodyStep in Run. reduce Run. rewrite invoke_from_run in Run. reduce Run.
  destruct (run P k "gcd_step" [locals s 0;locals s 1;locals s 2;locals s 3] (heap s))
    as [[ws out]|err] eqn:Step;reduce Run;[|discriminate].
  injection Run as Signal End. subst sig t.
  exact (conj eq_refl (progress _ _ _ _ _ _ _ _ Step Small Hot Nonzero Chosen)).
Qed.

Local Opaque bodyStep.
Lemma loop k s sig t :
  exec P k rounds s = Ok (sig,t) -> Good s ->
  sig = Normal /\ Inside (heap t) (locals t 2) (locals t 3).
Proof.
  revert s sig t. induction k as [|k IH];intros s sig t Run Before;
    [rewrite exec_zero in Run;discriminate|].
  rewrite exec_unroll in Run. cbn [rounds step evalC evalCmp evalE bind] in Run.
  destruct (X64Words.eqb (locals s 1) (W 0)) eqn:Zero;cbn [negb bind] in Run.
  - injection Run as Signal End. subst sig t.
    destruct Before as [_ [_ Chosen]]. unfold Pick in Chosen. rewrite Zero in Chosen.
    exact (conj eq_refl Chosen).
  - destruct (step P (exec P k) bodyStep s) as [[flag mid]|err] eqn:Step;
      cbn [bind] in Run;[|discriminate].
    destruct (round_step _ _ _ _ Step Before Zero) as [NormalStep GoodMid]. subst flag.
    exact (IH mid sig t Run GoodMid).
Qed.

Local Opaque rounds.
Theorem gcd k a b c d m vs t :
  run P k "nat_gcd" [a;b;c;d] m = Ok (vs,t) ->
  Upper m -> High m -> Pick m a b c d ->
  Inside t (hd (W 0) vs) (hd (W 0) (tl vs)).
Proof.
  intros Call Small Hot Old.
  destruct (@invoke_body _ _ _ _ _ _ _ _ code (AguaLEnvPromoteCv.from_run _ _ _ _ _ _ Call))
    as (sig & u & Body & Values & Last).
  destruct k as [|j]; [rewrite exec_zero in Body; discriminate|].
  injection Last as Same. subst t vs. rewrite exec_unroll in Body.
  cbn [body step] in Body. destruct (bind_ok Body) as [[flag mid] [Loop Tail]].
  rewrite <- exec_unroll in Loop.
  destruct (loop _ _ _ _ Loop (conj Small (conj Hot Old))) as [NormalStep End].
  subst flag. reduce Tail. injection Tail as Returned Final. subst sig u. exact End.
Qed.
End AguaLPendingLiteralGcd.
