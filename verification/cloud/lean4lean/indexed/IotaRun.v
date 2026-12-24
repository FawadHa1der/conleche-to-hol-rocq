(** Programs as trailing arguments through generated iota. The major
    premise is a constructor reached through a separate beta computation.
    Every evaluation of a major shares depth with the branch. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax EagerPolicy WhnfPolicy Checker SemanticModel
  DeclarativeTyping PatternConfluence.
From Joint Require Import Arrows WeakHead LabelledProgram CallReader ArrowReader
  ArrowMachine Singleton ExecutableIota.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition installed env := block Direct ++ env.
Definition M := ELam ix BDefault prop
  (ELam major BDefault (EApp B (EBVar 0)) (EPi NameAnon BDefault truth truth)).
Definition m := ELam field BDefault prop (ELam NameAnon BDefault truth (EBVar 0)).
Definition frame i t e := EApp (call Direct [LZero] M m i t) e.
Definition idMajor := ELam NameAnon BDefault (EApp B bottom) (EBVar 0).
Fixpoint delay n :=
  match n with 0 => EApp C bottom | S k => EApp idMajor (delay k) end.
Definition layer n e := frame bottom (delay n) e.
Fixpoint stack ns e :=
  match ns with [] => e | n::rest => layer n (stack rest e) end.

Section Execution.
Variable (env:environment) (ps:list name) (g:Syntax.context).
Let ds := installed env.

Lemma core_delay n : forall f,
  core f ds ps g (delay n) =
    if n+2 <=? f then Accept (EApp C bottom) else Decline OutOfFuel.
Proof.
  induction n as [|n ih];intros [|[|f]];try reflexivity.
  - exact (ih 0).
  - exact (ih (S f)).
Qed.

Lemma delay_run n f :
  whnf_method (checker f ds ps) g (delay n) =
    if n+2 <=? f then Accept (EApp C bottom) else Decline OutOfFuel.
Proof.
  destruct f as [|f];[destruct n;reflexivity|].
  change (whnf_loop (whnf_round_limit NormalReduction) (checker f ds ps) f ds ps g (delay n) =
    if n+2 <=? S f then Accept (EApp C bottom) else Decline OutOfFuel).
  pose proof (core_delay n (S f)) as r. rewrite expand_core in r.
  destruct (n+2 <=? S f).
  - apply first_round. unfold whnf_round_step. now rewrite r.
  - unfold whnf_loop. apply run_whnf_rounds_decline. unfold whnf_round_step. now rewrite r.
Qed.

Lemma recursor_short rec k i t e : whnf_method rec g t = Decline OutOfFuel ->
  core_reduce_recursor rec k ds g (frame i t e) = Decline OutOfFuel.
Proof.
  intro no. unfold core_reduce_recursor,frame,call,start,argument.
  cbn [core_spine indexed].
  change (find_decl _ _) with (Some (recAt Direct true)).
  cbn [recAt decl_kind_of decl_type rec_num_motives rec_num_params rec_num_minors
      rec_num_indices rec_k nindices Nat.add nth_error core_major_induct
      recTy with_index indexed argument B core_spine fst].
  unfold core_to_constructor. now rewrite no.
Qed.

Lemma core_frame i n e f :
  core (S (S (S f))) ds ps g (frame i (delay n) e) =
    if n <=? f then core f ds ps g e else Decline OutOfFuel.
Proof.
  assert (step : core_reduce_recursor (checker (S (S f)) ds ps) (S (S f))
    ds g (frame i (delay n) e) =
    if n <=? f then Accept (Some (core_apps (rhs Direct [LZero]) [M;m;bottom;e]))
    else Decline OutOfFuel).
  { pose proof (delay_run n (S (S f))) as run.
    destruct (Nat.leb_spec (n+2) (S (S f))), (Nat.leb_spec n f);try lia.
    - exact (@dispatch ds Direct _ (S (S f)) g [LZero] M m i _ [e] _ [] [bottom]
        (conj eq_refl eq_refl) run eq_refl).
    - exact (recursor_short _ i e run). }
  change ((a <- core_reduce_recursor (checker (S (S f)) ds ps) (S (S f)) ds g
      (frame i (delay n) e) ;;
    match a with
    | Some z => core (S (S f)) ds ps g z
    | None => Accept (frame i (delay n) e)
    end) = if n <=? f then core f ds ps g e else Decline OutOfFuel).
  rewrite step. destruct (n <=? f);[destruct f|];reflexivity.
Qed.

Lemma short i n e f : f < 3 ->
  core f ds ps g (frame i (delay n) e) = Decline OutOfFuel.
Proof. destruct f as [|[|[|f]]];intros h;try lia;destruct n;reflexivity. Qed.

End Execution.

Print Assumptions core_delay.
Print Assumptions delay_run.
Print Assumptions recursor_short.
Print Assumptions core_frame.
Print Assumptions short.
