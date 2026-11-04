(** Actual program WF supplies each callee's body/read/frame checks and
    checks call arity. Lookup facts are proved over the concrete program
    association list, including the unique-name check. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat.
From ConLeche Require Import AguaL AguaLTable AguaLCompilerWF AguaLWFReads AguaLReturnFallback.
Import ListNotations AguaLTable AguaLCompilerWF AguaLWFReads AguaLReturnFallback.
Set Implicit Arguments.
Module AguaLWFProgram.
Lemma lookup_member p f fd : AguaL.lookup p f=Some fd -> In (f,fd) p.
Proof.
  induction p as [|[g gd] p IH]; cbn [AguaL.lookup]; [discriminate|].
  destruct (String.eqb f g) eqn:Eq; intro Found.
  - apply String.eqb_eq in Eq; inversion Found; subst; left; reflexivity.
  - right; apply IH,Found.
Qed.
Theorem namesUnique_nodup names : namesUnique names=true -> NoDup names.
Proof.
  induction names as [|x xs IH]; [constructor|]. cbn [namesUnique]; rewrite andb_true_iff; intros [Not Rest]; constructor.
  - intro Member; apply negb_true_iff in Not; assert (Yes:existsb (String.eqb x) xs=true).
    { apply existsb_exists; exists x; split; [exact Member|apply String.eqb_refl]. } congruence.
  - apply IH,Rest.
Qed.
Theorem programWF_functions t p : programWF t p=true -> forall f fd,In (f,fd) p -> functionWF p t fd=true.
Proof.
  unfold programWF; rewrite !andb_true_iff; intros [[Functions _] _] f fd Member.
  apply forallb_forall with (x:=(f,fd)) in Functions; [exact Functions|exact Member].
Qed.
Theorem programWF_names t p : programWF t p=true -> NoDup (map fst p).
Proof. unfold programWF; rewrite !andb_true_iff; intros [[_ Names] _]; apply namesUnique_nodup,Names. Qed.
Theorem programWF_lookup t p f fd : programWF t p=true -> AguaL.lookup p f=Some fd -> functionWF p t fd=true.
Proof. intros WF Found; eapply programWF_functions; [exact WF|eapply lookup_member,Found]. Qed.
Theorem callWF_lookup p nl t xs f es : stmtWF p nl t (AguaL.Call xs f es)=true ->
  exists fd,AguaL.lookup p f=Some fd /\ List.length es=AguaL.nparams fd /\
    forallb (fun x=>x <? nl) xs=true /\ (List.length xs<=nres t)%nat /\ forallb (exprWF nl t) es=true.
Proof.
  cbn [stmtWF]; rewrite !andb_true_iff; intros [[[Dest Count] Args] Lookup]; apply Nat.leb_le in Count.
  destruct (AguaL.lookup p f) as [fd|] eqn:Found; [|discriminate]; apply Nat.eqb_eq in Lookup; exists fd; auto.
Qed.
Theorem callWF_values p nl t xs f es l vs : stmtWF p nl t (AguaL.Call xs f es)=true -> AguaL.evalArgs es l=AguaL.Ok vs ->
  exists fd,AguaL.lookup p f=Some fd /\ List.length vs=AguaL.nparams fd.
Proof.
  intros WF Eval; destruct (@callWF_lookup p nl t xs f es WF) as [fd [Found [Count _]]].
  exists fd; split; [exact Found|rewrite (@evalArgs_length es l vs Eval); exact Count].
Qed.
Print Assumptions programWF_lookup.
Print Assumptions callWF_values.
End AguaLWFProgram.
