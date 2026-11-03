(** Interpret the accepted source equations at literal arguments to build
    the recurrence-law record used by the native ground-result theorem. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SetTheory Syntax Denotes Semantics Kernel
  CoreLiterals CoreNative LiteralSound OpenTyping NatOperationChecks
  NatEquationContext NatRecurrenceValues NatRecurrenceGround.
Import ListNotations.
Unset Implicit Arguments.
Module NatEquationLaws.
Import CoreLiterals CoreNative OpenTyping NatOperationChecks NatEquationContext.
Section Laws.
Context {V : Type} `{ST : SetTheory V}.
Variable (env : Env) (m : EnvModel env) (phi : Name -> nat).
Let cv := em_cval m.
Let value := NatRecurrenceGround.value env cv phi.
Let number := NatRecurrenceGround.number cv phi.
Let enabled := NatRecurrenceGround.enabled env.
Hypothesis guards : forall c, Name_mem c natOpNames=true -> enabled c -> natOpGuard env c=true.
Hypothesis certificates : forall c, Name_mem c natOpNames=true -> enabled c -> forall rho,
  Sat cv env phi gamma rho -> forall ab, In ab (natOpEquations 0 c) ->
  interp cv env phi rho (readAt 2 (fst ab))=interp cv env phi rho (readAt 2 (snd ab)).
Lemma nat_supported : forall c, Name_mem c natOpNames=true -> enabled c -> natLitSupported env=true.
Proof.
  intros c hc he; pose proof (guards c hc he) as h; unfold natOpGuard in h.
  apply Bool.andb_true_iff in h as [h _]; apply Bool.andb_true_iff in h as [h _]; exact h.
Qed.
Lemma zero : natLitSupported env=true -> value natZeroName=number 0.
Proof.
  intro hn; destruct (LiteralSound.nat_guard env hn) as [_ [[ci [hf [hp ht]]] _]].
  unfold value,NatRecurrenceGround.value,number,NatRecurrenceGround.number; cbn [interp interp_natLit]; rewrite hf,hp; reflexivity.
Qed.
Lemma successor : natLitSupported env=true -> forall n,
  NatRecurrenceValues.op1 app value natSuccName (number n)=number (S n).
Proof. intros hn n; symmetry; exact (NatRecurrenceGround.successor env cv phi hn n). Qed.
Lemma ground : forall c, Name_mem c natOpNames=true -> enabled c -> forall n k ab,
  In ab (natOpEquations 0 c) ->
  interp cv env phi (push (number k) (push (number n) (fun _=>empty))) (readAt 2 (fst ab))=
  interp cv env phi (push (number k) (push (number n) (fun _=>empty))) (readAt 2 (snd ab)).
Proof.
  intros c hc he n k ab hi; apply certificates with (c:=c); try assumption.
  pose proof (nat_supported c hc he) as hn; destruct (LiteralSound.nat_guard env hn) as [hNat _].
  apply (NatEquationContext.sat env m phi hNat (fun _=>empty)).
  - exact (proj2 (proj2 (proj2 (LiteralSound.nat_infer_sound m phi [] n hn (fun _=>empty) I)))).
  - exact (proj2 (proj2 (proj2 (LiteralSound.nat_infer_sound m phi [] k hn (fun _=>empty) I)))).
Qed.
Theorem laws : NatRecurrenceValues.Laws app value number enabled.
Proof.
  constructor.
  - intro he; pose proof (ground natPredName eq_refl he 0 0) as h.
    specialize (h _ (or_introl eq_refl)); change (NatRecurrenceValues.op1 app value natPredName (value natZeroName)=value natZeroName) in h.
    rewrite (zero (nat_supported natPredName eq_refl he)) in h; exact h.
  - intros he n; pose proof (ground natPredName eq_refl he n 0) as h.
    specialize (h _ (or_intror (or_introl eq_refl))).
    change (NatRecurrenceValues.op1 app value natPredName (NatRecurrenceValues.op1 app value natSuccName (number n))=number n) in h.
    rewrite (successor (nat_supported natPredName eq_refl he)) in h; exact h.
  - intros he n; pose proof (ground natAddName eq_refl he n 0) as h.
    specialize (h _ (or_introl eq_refl)); change (NatRecurrenceValues.op2 app value natAddName (number n) (value natZeroName)=number n) in h.
    rewrite (zero (nat_supported natAddName eq_refl he)) in h; exact h.
  - intros he n k; pose proof (ground natAddName eq_refl he n k) as h.
    specialize (h _ (or_intror (or_introl eq_refl))).
    change (NatRecurrenceValues.op2 app value natAddName (number n) (NatRecurrenceValues.op1 app value natSuccName (number k))=
      NatRecurrenceValues.op1 app value natSuccName (NatRecurrenceValues.op2 app value natAddName (number n) (number k))) in h.
    rewrite (successor (nat_supported natAddName eq_refl he)) in h; exact h.
  - intros he n; pose proof (ground natSubName eq_refl he n 0) as h.
    specialize (h _ (or_introl eq_refl)); change (NatRecurrenceValues.op2 app value natSubName (number n) (value natZeroName)=number n) in h.
    rewrite (zero (nat_supported natSubName eq_refl he)) in h; exact h.
  - intros he n k; pose proof (ground natSubName eq_refl he n k) as h.
    specialize (h _ (or_intror (or_introl eq_refl))).
    change (NatRecurrenceValues.op2 app value natSubName (number n) (NatRecurrenceValues.op1 app value natSuccName (number k))=
      NatRecurrenceValues.op1 app value natPredName (NatRecurrenceValues.op2 app value natSubName (number n) (number k))) in h.
    rewrite (successor (nat_supported natSubName eq_refl he)) in h; exact h.
  - intros he n; pose proof (ground natMulName eq_refl he n 0) as h.
    specialize (h _ (or_introl eq_refl)); change (NatRecurrenceValues.op2 app value natMulName (number n) (value natZeroName)=value natZeroName) in h.
    rewrite (zero (nat_supported natMulName eq_refl he)) in h; exact h.
  - intros he n k; pose proof (ground natMulName eq_refl he n k) as h.
    specialize (h _ (or_intror (or_introl eq_refl))).
    change (NatRecurrenceValues.op2 app value natMulName (number n) (NatRecurrenceValues.op1 app value natSuccName (number k))=
      NatRecurrenceValues.op2 app value natAddName (NatRecurrenceValues.op2 app value natMulName (number n) (number k)) (number n)) in h.
    rewrite (successor (nat_supported natMulName eq_refl he)) in h; exact h.
  - intros he n; pose proof (ground natPowName eq_refl he n 0) as h.
    specialize (h _ (or_introl eq_refl)); change (NatRecurrenceValues.op2 app value natPowName (number n) (value natZeroName)=NatRecurrenceValues.op1 app value natSuccName (value natZeroName)) in h.
    rewrite (zero (nat_supported natPowName eq_refl he)),(successor (nat_supported natPowName eq_refl he)) in h; exact h.
  - intros he n k; pose proof (ground natPowName eq_refl he n k) as h.
    specialize (h _ (or_intror (or_introl eq_refl))).
    change (NatRecurrenceValues.op2 app value natPowName (number n) (NatRecurrenceValues.op1 app value natSuccName (number k))=
      NatRecurrenceValues.op2 app value natMulName (NatRecurrenceValues.op2 app value natPowName (number n) (number k)) (number n)) in h.
    rewrite (successor (nat_supported natPowName eq_refl he)) in h; exact h.
  - intro he; pose proof (ground natBeqName eq_refl he 0 0) as h.
    specialize (h _ (or_introl eq_refl)); change (NatRecurrenceValues.op2 app value natBeqName (value natZeroName) (value natZeroName)=value boolTrueName) in h.
    rewrite (zero (nat_supported natBeqName eq_refl he)) in h; exact h.
  - intros he k; pose proof (ground natBeqName eq_refl he 0 k) as h.
    specialize (h _ (or_intror (or_introl eq_refl))).
    change (NatRecurrenceValues.op2 app value natBeqName (value natZeroName) (NatRecurrenceValues.op1 app value natSuccName (number k))=value boolFalseName) in h.
    rewrite (zero (nat_supported natBeqName eq_refl he)),(successor (nat_supported natBeqName eq_refl he)) in h; exact h.
  - intros he n; pose proof (ground natBeqName eq_refl he n 0) as h.
    specialize (h _ (or_intror (or_intror (or_introl eq_refl)))).
    change (NatRecurrenceValues.op2 app value natBeqName (NatRecurrenceValues.op1 app value natSuccName (number n)) (value natZeroName)=value boolFalseName) in h.
    rewrite (zero (nat_supported natBeqName eq_refl he)),(successor (nat_supported natBeqName eq_refl he)) in h; exact h.
  - intros he n k; pose proof (ground natBeqName eq_refl he n k) as h.
    specialize (h _ (or_intror (or_intror (or_intror (or_introl eq_refl))))).
    change (NatRecurrenceValues.op2 app value natBeqName (NatRecurrenceValues.op1 app value natSuccName (number n)) (NatRecurrenceValues.op1 app value natSuccName (number k))=
      NatRecurrenceValues.op2 app value natBeqName (number n) (number k)) in h.
    rewrite !(successor (nat_supported natBeqName eq_refl he)) in h; exact h.
  - intros he k; pose proof (ground natBleName eq_refl he 0 k) as h.
    specialize (h _ (or_introl eq_refl)); change (NatRecurrenceValues.op2 app value natBleName (value natZeroName) (number k)=value boolTrueName) in h.
    rewrite (zero (nat_supported natBleName eq_refl he)) in h; exact h.
  - intros he n; pose proof (ground natBleName eq_refl he n 0) as h.
    specialize (h _ (or_intror (or_introl eq_refl))).
    change (NatRecurrenceValues.op2 app value natBleName (NatRecurrenceValues.op1 app value natSuccName (number n)) (value natZeroName)=value boolFalseName) in h.
    rewrite (zero (nat_supported natBleName eq_refl he)),(successor (nat_supported natBleName eq_refl he)) in h; exact h.
  - intros he n k; pose proof (ground natBleName eq_refl he n k) as h.
    specialize (h _ (or_intror (or_intror (or_introl eq_refl)))).
    change (NatRecurrenceValues.op2 app value natBleName (NatRecurrenceValues.op1 app value natSuccName (number n)) (NatRecurrenceValues.op1 app value natSuccName (number k))=
      NatRecurrenceValues.op2 app value natBleName (number n) (number k)) in h.
    rewrite !(successor (nat_supported natBleName eq_refl he)) in h; exact h.
Qed.
End Laws.
End NatEquationLaws.
Print Assumptions NatEquationLaws.laws.
